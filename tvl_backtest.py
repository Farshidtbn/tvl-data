# tvl_backtest.py
# Backtest of TVL based signals over all coins on DefiLlama.
# Signal A: TVL change over N days >= threshold  -> long
# Signal B: price/TVL below k * its own recent geometric mean -> long
# Signal C: same as B but with the real daily market cap from CoinMarketCap
# Stdlib only. Works with pypy3. No f-strings.
#
# Modes (python on GitHub, pypy3 on the phone):
#   download            -> NEW raw download from DefiLlama into tvl_raw.jsonl: full TVL series, full price
#                          series, a reason for every coin that cannot be used. Resumes from the file.
#   cmc                 -> daily close price and market cap from CoinMarketCap into tvl_cmc.jsonl
#                          (needs tvl_raw.jsonl). Used to fill price gaps/history and for signal C.
#   futures             -> builds futures_list.json from Binance public data (first month of USDT
#                          perpetual futures per coin) for the futures-only short test
#   coverage            -> report: why coins are unusable, first TVL / price dates, rescued coins
#   probe               -> asks DefiLlama about a sample of the coins that have NO TVL and prints why
#   futures-check       -> lists which coins matched Binance futures by ticker and which tickers are ambiguous
#   (no argument)       -> backtest from the files, no internet
#   funding             -> real Binance funding rates (public data) for the futures-eligible coins -> funding.json
#   portfolio           -> SHORT A portfolio simulation on futures coins: limited open positions, funding, fees,
#                          slippage, stop-loss, liquidation at +100%, equity curve and drawdown
#   horizon             -> longer holds (30/45/60/90/120 days) for the key long and short signals
#   stoploss            -> adverse-move distribution (mean, median, mode, spread) and stop-loss grid for short A,
#                          best stop chosen before 2024 and checked after 2024
#   leverage            -> futures short A portfolio: best leverage, margin share, max positions and exit rule,
#                          with reward/risk, profit factor, liquidations, drawdown (funding real or assumed)
#   collect             -> DAILY COLLECTOR: appends new periods of every dataset (TVL, prices, CoinMarketCap,
#                          Binance candles 1d/4h/1h and more, funding) to store_*.jsonl.gz, retries, keeps a gap file
#   gaps                -> only retry the open gaps in gaps.json (run it every few hours); alternatives fill after
#                          repeated failure and are labelled A; a later primary value replaces them (label P)
#   collect-status      -> report of the stores and the gap file
#   exits               -> short A exit rules: none, stop, trailing stop, target and combinations (leverage 1x),
#                          conservative and optimistic fills, before/after 2024, all coins and futures coins
#   stability           -> time split (before/after 2024), same-day excess and size groups for every signal
#                          (also printed at the end of the default report)
#   control             -> SEPARATE control test: TVL signals vs price-only twins
#   short               -> SEPARATE short-side test + robustness (loss cap, stop-loss) + futures-only
#   download-legacy / mcap / cmctest -> older modes (tvl_cache.jsonl, tvl_mcap.jsonl), kept as they were
# If tvl_raw.jsonl exists the backtest uses it (plus tvl_cmc.jsonl); otherwise the older files.
# On the phone put the files in /storage/emulated/0/Download/

import collections
import csv
import datetime
import gzip
import io
import json
import math
import os
import re
import sys
import time
import urllib.error
import urllib.request
import zipfile

# ---------------- CONFIG ----------------
OUT_DIR = "/storage/emulated/0/Download"
MAX_COINS = 0            # 0 = all coins; a number = only the biggest by TVL
MIN_COMMON_DAYS = 200    # coin needs at least this many days with both price and TVL
FEE = 0.001              # per side (0.1%), so 0.2% round trip
MIN_TRADES_PER_COIN = 10 # coin counts in "coins" and "prof" only with this many trades
SLEEP = 0.12             # pause between requests (seconds)
HOLDS = [7, 14, 30]
A_LOOKBACKS = [7, 14, 30]
A_THRESHOLDS = [0.10, 0.20, 0.30, 0.50]
B_WINDOWS = [60, 90, 180]
B_FACTORS = [0.50, 0.70, 0.85]
TOP_SHOW = 15
MAX_DAILY_JUMP = 20.0     # a day-to-day price change bigger than this factor (up or down) is a data error; 0 = off
CMC_CHUNK_DAYS = 365     # days per request for CoinMarketCap daily history
PORT_SETS = [(30, 0.30, 30), (30, 0.20, 30), (30, 0.10, 30), (14, 0.20, 30)]  # (TVL lookback days, TVL fall, hold days)
PORT_MAXP = [5, 10, 20]          # maximum open positions at the same time
PORT_STOPS = [None, 0.2, 0.5]    # stop-loss on daily closes (None = no stop; liquidation at +100% always applies)
PORT_SLIP = [0.001, 0.003]       # extra cost per side for slippage
PORT_ASSUMED_FUNDING = -0.0003   # per day, used ONLY if funding.json is missing; negative = the short pays
STOPS = [0.2, 0.5]        # short stop-loss tests (price rises this much above entry, checked on daily closes)
FUT_MIN_PEAK_TVL = 1000000  # futures-only test: a coin must have peak TVL of at least this (0 = off); ticker matching alone proved unreliable
SPIKE_FACTOR = 0         # 0 = off. 3 = also remove one-day price spikes 3x away from BOTH neighbours (test showed it matters)
MAX_MINUTES = float(os.environ.get("TVL_MAX_MINUTES", "0"))  # 0 = no limit (used by GitHub)
# ----------------------------------------

if not os.path.isdir(OUT_DIR):
    OUT_DIR = "."

SKIP_KEYS = ("staking", "pool2", "borrowed", "treasury", "vesting", "offers")


def get_json(url, tries=6):
    last = None
    for k in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=60) as r:
                return json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return None
            last = e
            time.sleep(2 * (k + 1))
        except Exception as e:
            last = e
            time.sleep(2 * (k + 1))
    raise RuntimeError("request failed: " + url + " " + str(last))


def load_groups():
    prots = get_json("https://api.llama.fi/protocols")
    groups = {}
    for p in prots:
        gid = p.get("gecko_id")
        if not gid:
            continue
        if p.get("category") == "CEX":
            continue
        g = groups.get(gid)
        if g is None:
            g = {"slugs": [], "tvl": 0.0, "cmc": None, "sym": (p.get("symbol") or "").upper()}
            groups[gid] = g
        if not g["cmc"] and p.get("cmcId"):
            g["cmc"] = str(p.get("cmcId"))
        g["slugs"].append(p["slug"])
        g["tvl"] += float(p.get("tvl") or 0)
    ids = sorted(groups, key=lambda x: -groups[x]["tvl"])
    if MAX_COINS:
        ids = ids[:MAX_COINS]
    return ids, groups


def protocol_tvl_days(slug):
    d = get_json("https://api.llama.fi/protocol/" + slug)
    out = {}
    if not d:
        return out
    arr = d.get("tvl")
    if arr:
        for row in arr:
            out[int(row["date"]) // 86400] = float(row["totalLiquidityUSD"])
        return out
    for k, v in (d.get("chainTvls") or {}).items():
        if "-" in k or k in SKIP_KEYS:
            continue
        for row in v.get("tvl", []):
            day = int(row["date"]) // 86400
            out[day] = out.get(day, 0.0) + float(row["totalLiquidityUSD"])
    return out


def coin_price_days(gid, first_day):
    out = {}
    today = int(time.time()) // 86400
    start = first_day
    while start <= today:
        span = min(365, today - start + 2)
        url = ("https://coins.llama.fi/chart/coingecko:%s?start=%d&span=%d&period=1d"
               % (gid, start * 86400, span))
        d = get_json(url)
        if d:
            c = (d.get("coins") or {}).get("coingecko:" + gid)
            if c:
                for row in c.get("prices", []):
                    out[int(row["timestamp"]) // 86400] = float(row["price"])
        start += 365
        time.sleep(SLEEP)
    return out


def build(tv, pr):
    days = [d for d in tv if d in pr and tv[d] > 0 and pr[d] > 0]
    if len(days) < MIN_COMMON_DAYS:
        return None
    d0 = min(days)
    d1 = max(days)
    n = d1 - d0 + 1
    P = [None] * n
    T = [None] * n
    for d in days:
        P[d - d0] = float("%.8g" % pr[d])
        T[d - d0] = float(int(tv[d]))
    return d0, P, T


def load_cache(path):
    done = {}
    if os.path.exists(path):
        with open(path) as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    r = json.loads(line)
                except Exception:
                    continue
                done[r["id"]] = r
    return done


def download_all(ids, groups, cache_path):
    done = load_cache(cache_path)
    f = open(cache_path, "a")
    failed = 0
    total = len(ids)
    t0 = time.time()
    for k, gid in enumerate(ids):
        if gid in done:
            continue
        if MAX_MINUTES and (time.time() - t0) > MAX_MINUTES * 60:
            print("Time budget reached. Run again to continue.")
            break
        try:
            tv = {}
            for slug in groups[gid]["slugs"]:
                for day, v in protocol_tvl_days(slug).items():
                    tv[day] = tv.get(day, 0.0) + v
                time.sleep(SLEEP)
            rec = {"id": gid, "skip": 1}
            if tv:
                pr = coin_price_days(gid, min(tv))
                b = build(tv, pr)
                if b is not None:
                    rec = {"id": gid, "d0": b[0], "P": b[1], "T": b[2]}
        except RuntimeError as e:
            failed += 1
            print("[%d/%d] %s FAILED (will retry next run)" % (k + 1, total, gid))
            continue
        f.write(json.dumps(rec) + "\n")
        f.flush()
        done[gid] = rec
        if rec.get("skip"):
            print("[%d/%d] %s skipped (not enough data)" % (k + 1, total, gid))
        else:
            print("[%d/%d] %s ok, %d days" % (k + 1, total, gid, len(rec["P"])))
    f.close()
    if failed:
        print("Failed coins: %d. Run again to retry them." % failed)
    return done


def fetch_text(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.status, r.read().decode("utf-8", "replace")


def analyze_cmc_html(html):
    out = {}
    out["size_kb"] = len(html) // 1024
    out["has_next_data"] = ("__NEXT_DATA__" in html)
    ids = re.findall(r"/img/coins/\d+x\d+/(\d+)\.png", html)
    out["coin_ids_in_html"] = len(set(ids))
    out["first_ids"] = list(dict.fromkeys(ids))[:10]
    out["dollar_values"] = len(re.findall(r"\$[\d,]+\.\d\d", html))
    for key in ("marketCap", "circulatingSupply", "cmcRank", "totalSupply"):
        out["json_" + key] = html.count('"' + key + '"')
    m = re.search(r'"(marketCap|circulatingSupply)"', html)
    out["json_snippet"] = html[max(0, m.start() - 150): m.start() + 250] if m else ""
    return out


def cmc_test(date):
    url = "https://coinmarketcap.com/historical/%s/" % date
    print("Fetching: " + url)
    try:
        status, html = fetch_text(url)
    except Exception as e:
        print("FAILED: " + str(e))
        return
    path = os.path.join(OUT_DIR, "cmc_test_%s.html" % date)
    with open(path, "w") as f:
        f.write(html)
    print("HTTP status: %s | saved raw page: %s" % (status, path))
    a = analyze_cmc_html(html)
    print("page size (KB): %d" % a["size_kb"])
    print("has __NEXT_DATA__ block: %s" % a["has_next_data"])
    print("distinct coin ids found (from icons): %d" % a["coin_ids_in_html"])
    print("first ids: %s" % a["first_ids"])
    print("dollar amounts found in page text: %d" % a["dollar_values"])
    print("JSON keys count: marketCap=%d circulatingSupply=%d cmcRank=%d totalSupply=%d" %
          (a["json_marketCap"], a["json_circulatingSupply"], a["json_cmcRank"], a["json_totalSupply"]))
    if a["json_snippet"]:
        print("--- snippet around first JSON key ---")
        print(a["json_snippet"])
        print("--- end snippet ---")
    print("Send me these lines (everything above) to decide the next step.")


def parse_day(ts):
    # "2025-05-06T00:00:00.000Z" -> days since 1970-01-01
    return datetime.date(int(ts[0:4]), int(ts[5:7]), int(ts[8:10])).toordinal() - 719163


def cmc_mcap_days(cid, first_day, last_day):
    # CoinMarketCap daily candle of day d closes at the end of day d,
    # so it is stored under index d+1 (the start of the next day) to avoid looking ahead.
    out = {}
    start = first_day - 1
    while start <= last_day:
        end = min(start + CMC_CHUNK_DAYS, last_day)
        url = ("https://api.coinmarketcap.com/data-api/v3/cryptocurrency/historical"
               "?id=%s&convertId=2781&timeStart=%d&timeEnd=%d"
               % (cid, start * 86400, (end + 1) * 86400 - 1))
        d = get_json(url)
        quotes = ((d or {}).get("data") or {}).get("quotes") or []
        for q in quotes:
            qq = q.get("quote") or {}
            mc = qq.get("marketCap")
            to = q.get("timeOpen")
            if mc and to:
                out[parse_day(to) + 1] = float(mc)
        start = end + 1
        time.sleep(SLEEP)
    return out


def mcap_all(ids, groups, tvl_done, path):
    done = load_cache(path)
    f = open(path, "a")
    failed = 0
    nocmc = 0
    total = len(ids)
    t0 = time.time()
    for k, gid in enumerate(ids):
        rec = tvl_done.get(gid)
        if not rec or rec.get("skip") or gid in done:
            continue
        cid = groups[gid].get("cmc")
        if not cid:
            nocmc += 1
            continue
        if MAX_MINUTES and (time.time() - t0) > MAX_MINUTES * 60:
            print("Time budget reached. Run again to continue.")
            break
        try:
            n = len(rec["P"])
            d0 = rec["d0"]
            days = cmc_mcap_days(cid, d0, d0 + n - 1)
        except RuntimeError:
            failed += 1
            print("[%d/%d] %s FAILED (will retry next run)" % (k + 1, total, gid))
            continue
        M = [None] * n
        cnt = 0
        for day, v in days.items():
            i = day - d0
            if 0 <= i < n:
                M[i] = float("%.8g" % v)
                cnt += 1
        if cnt >= MIN_COMMON_DAYS // 2:
            out = {"id": gid, "d0": d0, "cmc": cid, "M": M}
        else:
            out = {"id": gid, "skip": 1}
        f.write(json.dumps(out) + "\n")
        f.flush()
        print("[%d/%d] %s market cap days: %d" % (k + 1, total, gid, cnt))
    f.close()
    print("Coins without a CoinMarketCap id: %d" % nocmc)
    if failed:
        print("Failed coins: %d. Run again to retry them." % failed)


def _clean_jumps(P):
    # Splits the series where the price jumps by more than MAX_DAILY_JUMP in one day
    # and keeps only the longest clean piece. Returns (new list, number of points removed).
    if not MAX_DAILY_JUMP:
        return P, 0
    n = len(P)
    segs = []
    start = None
    last = None
    cnt = 0
    for i in range(n):
        v = P[i]
        if v is None:
            continue
        if last is not None and (v / last > MAX_DAILY_JUMP or v / last < 1.0 / MAX_DAILY_JUMP):
            segs.append((cnt, start, i - 1))
            start = None
            cnt = 0
        if start is None:
            start = i
        cnt += 1
        last = v
    if start is not None:
        segs.append((cnt, start, n - 1))
    if len(segs) <= 1:
        return P, 0
    best = max(segs)
    out = [None] * n
    kept = 0
    for i in range(best[1], best[2] + 1):
        out[i] = P[i]
        if P[i] is not None:
            kept += 1
    total = sum(1 for v in P if v is not None)
    return out, total - kept


def _median(v):
    t = sorted(v)
    n = len(t)
    return t[n // 2] if n % 2 else (t[n // 2 - 1] + t[n // 2]) / 2.0


def remove_spikes(P, F):
    idx = [i for i, v in enumerate(P) if v is not None]
    out = list(P)
    cnt = 0
    for k in range(2, len(idx) - 2):
        i = idx[k]
        prev = [P[idx[j]] for j in range(max(0, k - 3), k)]
        nxt = [P[idx[j]] for j in range(k + 1, min(len(idx), k + 4))]
        mp = _median(prev)
        mn = _median(nxt)
        v = P[i]
        if (v / mp > F and v / mn > F) or (v / mp < 1.0 / F and v / mn < 1.0 / F):
            out[i] = None
            cnt += 1
    return out, cnt


def clean_price(P):
    out, r1 = _clean_jumps(P)
    if SPIKE_FACTOR:
        out, r2 = remove_spikes(out, SPIKE_FACTOR)
        r1 += r2
    return out, r1


def run(sig, P, H):
    n = len(P)
    i = 0
    cnt = 0
    s = 0.0
    w = 0
    lim = n - 1 - H
    while i < lim:
        if sig[i]:
            pe = P[i + 1]
            px = P[i + 1 + H]
            if pe is not None and px is not None:
                r = px * (1 - FEE) / (pe * (1 + FEE)) - 1
                cnt += 1
                s += r
                if r > 0:
                    w += 1
                i += 1 + H
                continue
        i += 1
    return cnt, s, w


def roll_mean(R, W):
    n = len(R)
    S = [0.0] * (n + 1)
    C = [0] * (n + 1)
    for i in range(n):
        if R[i] is not None:
            S[i + 1] = S[i] + R[i]
            C[i + 1] = C[i] + 1
        else:
            S[i + 1] = S[i]
            C[i + 1] = C[i]
    M = [None] * n
    need = int(W * 0.8)
    for i in range(W, n):
        c = C[i] - C[i - W]
        if c >= need:
            M[i] = (S[i] - S[i - W]) / c
    return M


def add(res, key, r):
    cnt, s, w = r
    e = res.get(key)
    if e is None:
        e = [0, 0.0, 0, 0, 0]
        res[key] = e
    e[0] += cnt
    e[1] += s
    e[2] += w
    if cnt >= MIN_TRADES_PER_COIN:
        e[3] += 1
        if s > 0:
            e[4] += 1


def backtest(recs, mcaps):
    res = {}
    base_all = {}
    base_c = {}
    for H in HOLDS:
        base_all[H] = [0, 0.0]
        base_c[H] = [0, 0.0]
    info = {"coins": 0, "glitch_coins": 0, "removed": 0, "mcap_coins": 0}
    for rec in recs:
        if rec.get("skip"):
            continue
        P, removed = clean_price(rec["P"])
        if removed:
            info["glitch_coins"] += 1
            info["removed"] += removed
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        T = rec["T"]
        n = len(P)
        info["coins"] += 1
        mrec = mcaps.get(rec["id"])
        M = None
        if mrec and not mrec.get("skip") and len(mrec["M"]) == n:
            M = mrec["M"]
            info["mcap_coins"] += 1
        for H in HOLDS:
            bs = 0.0
            bc = 0
            for j in range(n - H):
                a = P[j]
                b = P[j + H]
                if a is not None and b is not None:
                    bc += 1
                    bs += b * (1 - FEE) / (a * (1 + FEE)) - 1
            base_all[H][0] += bc
            base_all[H][1] += bs
            if M is not None:
                base_c[H][0] += bc
                base_c[H][1] += bs
        # signal A
        for N in A_LOOKBACKS:
            chg = [None] * n
            for i in range(N, n):
                a = T[i]
                b = T[i - N]
                if a is not None and b is not None:
                    chg[i] = a / b - 1
            for thr in A_THRESHOLDS:
                sig = [(c is not None and c >= thr) for c in chg]
                for H in HOLDS:
                    add(res, ("A", N, thr, H), run(sig, P, H))
        # signal B (price / TVL)
        R = [None] * n
        for i in range(n):
            if P[i] is not None and T[i] is not None:
                R[i] = math.log(P[i] / T[i])
        for W in B_WINDOWS:
            Mn = roll_mean(R, W)
            for kf in B_FACTORS:
                lk = math.log(kf)
                sig = [(R[i] is not None and Mn[i] is not None and R[i] <= Mn[i] + lk)
                       for i in range(n)]
                for H in HOLDS:
                    rr = run(sig, P, H)
                    add(res, ("B", W, kf, H), rr)
                    if M is not None:
                        add(res, ("Bm", W, kf, H), rr)
        # signal C (market cap / TVL)
        if M is not None:
            R2 = [None] * n
            for i in range(n):
                if M[i] is not None and M[i] > 0 and T[i] is not None and T[i] > 0:
                    R2[i] = math.log(M[i] / T[i])
            for W in B_WINDOWS:
                Mn = roll_mean(R2, W)
                for kf in B_FACTORS:
                    lk = math.log(kf)
                    sig = [(R2[i] is not None and Mn[i] is not None and R2[i] <= Mn[i] + lk)
                           for i in range(n)]
                    for H in HOLDS:
                        add(res, ("C", W, kf, H), run(sig, P, H))
    return res, base_all, base_c, info


def label(key):
    if key[0] == "A":
        return "TVLchg N=%d thr=%d%% hold=%d" % (key[1], int(round(key[2] * 100)), key[3])
    if key[0] == "B":
        return "P/TVL W=%d k=%.2f hold=%d" % (key[1], key[2], key[3])
    if key[0] == "Bm":
        return "P/TVL(C coins) W=%d k=%.2f hold=%d" % (key[1], key[2], key[3])
    return "MCap/TVL W=%d k=%.2f hold=%d" % (key[1], key[2], key[3])


def report(res, base_all, base_c, info):
    bavg = {}
    for name, bb in (("all", base_all), ("c", base_c)):
        bavg[name] = {}
        for H in HOLDS:
            c, s = bb[H]
            bavg[name][H] = (s / c) if c else 0.0
    rows = []
    for key, e in res.items():
        if e[0] == 0:
            continue
        bn = "c" if key[0] in ("C", "Bm") else "all"
        avg = e[1] / e[0]
        b = bavg[bn][key[3]]
        rows.append((key, e[0], e[3], e[4], 100.0 * e[2] / e[0],
                     100 * avg, 100 * b, 100 * (avg - b)))
    print("")
    print("Coins used: %d | coins with market cap data: %d | fee per side: %.2f%% | min trades per coin: %d"
          % (info["coins"], info["mcap_coins"], FEE * 100, MIN_TRADES_PER_COIN))
    print("Price cleaning (jump > %.0fx in one day): coins affected %d, price points removed %d"
          % (MAX_DAILY_JUMP, info["glitch_coins"], info["removed"]))
    print("avg% = mean return per trade; base% = mean return of ANY entry day with same hold;")
    print("edge% = avg% - base%; coins = coins with enough trades; prof = of them, coins with positive mean")
    print("Signal C and B-on-C-coins are compared with the base of ONLY the coins that have market cap data.")
    titles = (("A", "SIGNAL A: TVL change"),
              ("B", "SIGNAL B: price/TVL (market cap proxy)"),
              ("C", "SIGNAL C: real market cap/TVL (CoinMarketCap)"),
              ("Bm", "SIGNAL B (price/TVL) on the SAME coins as C (like for like)"))
    for sg, title in titles:
        sub = [r for r in rows if r[0][0] == sg]
        if not sub:
            continue
        sub.sort(key=lambda r: -r[7])
        print("")
        print("=== " + title + " (sorted by edge) ===")
        print("%-32s %7s %5s %5s %6s %8s %8s %8s" %
              ("setting", "n", "coins", "prof", "win%", "avg%", "base%", "edge%"))
        for r in sub[:TOP_SHOW]:
            print("%-32s %7d %5d %5d %6.1f %8.2f %8.2f %8.2f" %
                  (label(r[0]), r[1], r[2], r[3], r[4], r[5], r[6], r[7]))
    path = os.path.join(OUT_DIR, "tvl_results.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["setting", "n", "coins", "prof", "win_pct", "avg_pct", "base_pct", "edge_pct"])
        for r in sorted(rows, key=lambda r: (r[0][0], -r[7])):
            wr.writerow([r[0][0] + " " + label(r[0]), r[1], r[2], r[3], "%.2f" % r[4],
                         "%.3f" % r[5], "%.3f" % r[6], "%.3f" % r[7]])
    print("")
    print("All settings saved to: " + path)


def run_list(sig, P, H):
    n = len(P)
    i = 0
    out = []
    lim = n - 1 - H
    while i < lim:
        if sig[i]:
            pe = P[i + 1]
            px = P[i + 1 + H]
            if pe is not None and px is not None:
                out.append(px * (1 - FEE) / (pe * (1 + FEE)) - 1)
                i += 1 + H
                continue
        i += 1
    return out


def add_list(res, key, rets):
    e = res.get(key)
    if e is None:
        e = {"r": [], "coins": 0, "prof": 0}
        res[key] = e
    e["r"].extend(rets)
    if len(rets) >= MIN_TRADES_PER_COIN:
        e["coins"] += 1
        if sum(rets) > 0:
            e["prof"] += 1


def list_stats(rets):
    n = len(rets)
    if n == 0:
        return None
    sr = sorted(rets)
    avg = sum(sr) / n
    if n % 2:
        med = sr[n // 2]
    else:
        med = (sr[n // 2 - 1] + sr[n // 2]) / 2.0
    k = min(10, n)
    ex10 = (sum(sr) - sum(sr[-k:])) / (n - k) if n > k else None
    return n, 100 * avg, 100 * med, (100 * ex10 if ex10 is not None else None)


def fmt(v):
    return "%7.2f" % v if v is not None else "    n/a"


def control_mode(recs):
    res = {}
    base = {}
    for H in HOLDS:
        base[H] = [0, 0.0]
    ncoins = 0
    for rec in recs:
        if rec.get("skip"):
            continue
        P, removed = clean_price(rec["P"])
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        T = rec["T"]
        n = len(P)
        ncoins += 1
        for H in HOLDS:
            for j in range(n - H):
                a = P[j]
                b = P[j + H]
                if a is not None and b is not None:
                    base[H][0] += 1
                    base[H][1] += b * (1 - FEE) / (a * (1 + FEE)) - 1
        # A (TVL change) and K (price change, same rule)
        for N in A_LOOKBACKS:
            chg = [None] * n
            pch = [None] * n
            for i in range(N, n):
                if T[i] is not None and T[i - N] is not None:
                    chg[i] = T[i] / T[i - N] - 1
                if P[i] is not None and P[i - N] is not None:
                    pch[i] = P[i] / P[i - N] - 1
            for thr in A_THRESHOLDS:
                sa = [(c is not None and c >= thr) for c in chg]
                sk = [(c is not None and c >= thr) for c in pch]
                for H in HOLDS:
                    add_list(res, ("A", N, thr, H), run_list(sa, P, H))
                    add_list(res, ("K", N, thr, H), run_list(sk, P, H))
        # B (price/TVL cheap) and L (price alone cheap, same rule)
        R = [None] * n
        LP = [None] * n
        for i in range(n):
            if P[i] is not None:
                LP[i] = math.log(P[i])
                if T[i] is not None:
                    R[i] = math.log(P[i] / T[i])
        for W in B_WINDOWS:
            Mb = roll_mean(R, W)
            Ml = roll_mean(LP, W)
            for kf in B_FACTORS:
                lk = math.log(kf)
                sb = [(R[i] is not None and Mb[i] is not None and R[i] <= Mb[i] + lk) for i in range(n)]
                sl = [(LP[i] is not None and Ml[i] is not None and LP[i] <= Ml[i] + lk) for i in range(n)]
                for H in HOLDS:
                    add_list(res, ("B", W, kf, H), run_list(sb, P, H))
                    add_list(res, ("L", W, kf, H), run_list(sl, P, H))
    print("")
    print("CONTROL TEST | coins used: %d | fee per side: %.2f%%" % (ncoins, FEE * 100))
    print("base% (any entry day): " + "  ".join(
        "hold %d: %.2f" % (H, 100 * base[H][1] / base[H][0]) for H in HOLDS if base[H][0]))
    print("A = TVL rises; K = PRICE rises by the same amount (control).")
    print("B = price/TVL cheap; L = PRICE alone cheap by the same amount (control).")
    print("med = median trade return; ex10 = mean without the 10 best trades. All in %.")
    rows = []
    for first, second, title, mk in (("A", "K", "A (TVL) vs K (price control)", 1),
                                      ("B", "L", "B (price/TVL) vs L (price control)", 2)):
        print("")
        print("=== " + title + " ===")
        print("%-26s %6s %6s %7s %7s %7s %7s %7s %7s %7s" %
              ("setting", "n_1", "n_2", "avg_1", "avg_2", "1-2", "med_1", "med_2", "ex10_1", "ex10_2"))
        keys = sorted(k for k in res if k[0] == first)
        for k1 in keys:
            k2 = (second,) + k1[1:]
            s1 = list_stats(res[k1]["r"])
            s2 = list_stats(res[k2]["r"]) if k2 in res else None
            if s1 is None:
                continue
            if first == "A":
                name = "N=%d thr=%d%% hold=%d" % (k1[1], int(round(k1[2] * 100)), k1[3])
            else:
                name = "W=%d k=%.2f hold=%d" % (k1[1], k1[2], k1[3])
            a2 = s2[1] if s2 else None
            diff = (s1[1] - a2) if a2 is not None else None
            print("%-26s %6d %6s %s %s %s %s %s %s %s" %
                  (name, s1[0], (str(s2[0]) if s2 else "0"), fmt(s1[1]), fmt(a2), fmt(diff),
                   fmt(s1[2]), fmt(s2[2] if s2 else None), fmt(s1[3]), fmt(s2[3] if s2 else None)))
            rows.append([first + " vs " + second, name, s1[0], (s2[0] if s2 else 0),
                         "%.3f" % s1[1], ("%.3f" % a2) if a2 is not None else "",
                         "%.3f" % s1[2], ("%.3f" % s2[2]) if s2 else "",
                         ("%.3f" % s1[3]) if s1[3] is not None else "",
                         ("%.3f" % s2[3]) if (s2 and s2[3] is not None) else ""])
    path = os.path.join(OUT_DIR, "tvl_control.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["pair", "setting", "n_signal", "n_control", "avg_signal", "avg_control",
                     "med_signal", "med_control", "ex10_signal", "ex10_control"])
        for r in rows:
            wr.writerow(r)
    print("")
    print("Saved: " + path)


def run_list_short(sig, P, H):
    n = len(P)
    i = 0
    out = []
    lim = n - 1 - H
    while i < lim:
        if sig[i]:
            pe = P[i + 1]
            px = P[i + 1 + H]
            if pe is not None and px is not None:
                out.append((1 - FEE) - (px / pe) * (1 + FEE))
                i += 1 + H
                continue
        i += 1
    return out


def short_stats(rets):
    n = len(rets)
    if n == 0:
        return None
    sr = sorted(rets)
    avg = sum(sr) / n
    if n % 2:
        med = sr[n // 2]
    else:
        med = (sr[n // 2 - 1] + sr[n // 2]) / 2.0
    return n, 100 * avg, 100 * med, 100 * sr[0]


def short_mode(recs, mcaps):
    res = {}
    base = {}
    base_c = {}
    for H in HOLDS:
        base[H] = [0, 0.0]
        base_c[H] = [0, 0.0]
    ncoins = 0
    ncm = 0
    for rec in recs:
        if rec.get("skip"):
            continue
        P, removed = clean_price(rec["P"])
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        T = rec["T"]
        n = len(P)
        ncoins += 1
        mrec = mcaps.get(rec["id"])
        M = None
        if mrec and not mrec.get("skip") and len(mrec["M"]) == n:
            M = mrec["M"]
            ncm += 1
        for H in HOLDS:
            bs = 0.0
            bc = 0
            for j in range(n - H):
                a = P[j]
                b = P[j + H]
                if a is not None and b is not None:
                    bc += 1
                    bs += (1 - FEE) - (b / a) * (1 + FEE)
            base[H][0] += bc
            base[H][1] += bs
            if M is not None:
                base_c[H][0] += bc
                base_c[H][1] += bs
        # SA: TVL falls; SK: price falls by the same amount (control)
        for N in A_LOOKBACKS:
            chg = [None] * n
            pch = [None] * n
            for i in range(N, n):
                if T[i] is not None and T[i - N] is not None:
                    chg[i] = T[i] / T[i - N] - 1
                if P[i] is not None and P[i - N] is not None:
                    pch[i] = P[i] / P[i - N] - 1
            for thr in A_THRESHOLDS:
                sa = [(c is not None and c <= -thr) for c in chg]
                sk = [(c is not None and c <= -thr) for c in pch]
                for H in HOLDS:
                    add_list(res, ("SA", N, thr, H), run_list_short(sa, P, H))
                    add_list(res, ("SK", N, thr, H), run_list_short(sk, P, H))
        # SB: price/TVL expensive; SL: price alone expensive (control)
        R = [None] * n
        LP = [None] * n
        for i in range(n):
            if P[i] is not None:
                LP[i] = math.log(P[i])
                if T[i] is not None:
                    R[i] = math.log(P[i] / T[i])
        R2 = None
        if M is not None:
            R2 = [None] * n
            for i in range(n):
                if M[i] is not None and M[i] > 0 and T[i] is not None and T[i] > 0:
                    R2[i] = math.log(M[i] / T[i])
        for W in B_WINDOWS:
            Mb = roll_mean(R, W)
            Ml = roll_mean(LP, W)
            Mc = roll_mean(R2, W) if R2 is not None else None
            for kf in B_FACTORS:
                up = -math.log(kf)
                sb = [(R[i] is not None and Mb[i] is not None and R[i] >= Mb[i] + up) for i in range(n)]
                sl = [(LP[i] is not None and Ml[i] is not None and LP[i] >= Ml[i] + up) for i in range(n)]
                for H in HOLDS:
                    rb = run_list_short(sb, P, H)
                    add_list(res, ("SB", W, kf, H), rb)
                    add_list(res, ("SL", W, kf, H), run_list_short(sl, P, H))
                    if M is not None:
                        add_list(res, ("SBm", W, kf, H), rb)
                if Mc is not None:
                    sc = [(R2[i] is not None and Mc[i] is not None and R2[i] >= Mc[i] + up) for i in range(n)]
                    for H in HOLDS:
                        add_list(res, ("SC", W, kf, H), run_list_short(sc, P, H))
    print("")
    print("SHORT TEST | coins used: %d | with market cap: %d | fee per side: %.2f%%" % (ncoins, ncm, FEE * 100))
    print("Short return per trade = sell at next day price, buy back after the hold. Funding is NOT included.")
    print("base% (short on ANY day): " + "  ".join(
        "hold %d: %.2f" % (H, 100 * base[H][1] / base[H][0]) for H in HOLDS if base[H][0]))
    print("SA = TVL fell by thr; SK = PRICE fell by thr (control). SB = price/TVL expensive; SL = price alone expensive (control).")
    print("coins = coins with enough trades; prof = of them, coins with positive mean; worst = single worst trade (%).")
    rows = []
    for first, second, title in (("SA", "SK", "SHORT A: TVL falls (1) vs price falls (2)"),
                                 ("SB", "SL", "SHORT B: price/TVL expensive (1) vs price expensive (2)")):
        print("")
        print("=== " + title + " ===")
        print("%-22s %6s %5s %5s %7s %7s %7s %7s %8s" %
              ("setting", "n_1", "coins", "prof", "avg_1", "avg_2", "1-2", "med_1", "worst_1"))
        for k1 in sorted(k for k in res if k[0] == first):
            k2 = (second,) + k1[1:]
            s1 = short_stats(res[k1]["r"])
            s2 = short_stats(res[k2]["r"]) if k2 in res else None
            if s1 is None:
                continue
            if first == "SA":
                name = "N=%d thr=%d%% hold=%d" % (k1[1], int(round(k1[2] * 100)), k1[3])
            else:
                name = "W=%d k=%.2f hold=%d" % (k1[1], k1[2], k1[3])
            a2 = s2[1] if s2 else None
            diff = (s1[1] - a2) if a2 is not None else None
            print("%-22s %6d %5d %5d %s %s %s %s %8.1f" %
                  (name, s1[0], res[k1]["coins"], res[k1]["prof"], fmt(s1[1]), fmt(a2), fmt(diff),
                   fmt(s1[2]), s1[3]))
            rows.append([first + " vs " + second, name, s1[0], res[k1]["coins"], res[k1]["prof"],
                         "%.3f" % s1[1], ("%.3f" % a2) if a2 is not None else "",
                         "%.3f" % s1[2], "%.1f" % s1[3]])
    for sc_name, sc_title in (("SC", "SHORT C: real market cap/TVL expensive (only coins with market cap data)"),
                              ("SBm", "SHORT B (price/TVL) on the SAME coins as C (like for like)")):
        sc_keys = sorted(k for k in res if k[0] == sc_name)
        if not sc_keys:
            continue
        bc = {}
        for H in HOLDS:
            bc[H] = 100 * base_c[H][1] / base_c[H][0] if base_c[H][0] else 0.0
        print("")
        print("=== " + sc_title + " ===")
        print("%-22s %6s %5s %5s %7s %7s %7s %8s" % ("setting", "n", "coins", "prof", "avg", "base", "edge", "worst"))
        lst = []
        for k1 in sc_keys:
            s1 = short_stats(res[k1]["r"])
            if s1 is None:
                continue
            lst.append((s1[1] - bc[k1[3]], k1, s1))
        lst.sort(key=lambda t: -t[0])
        for edge, k1, s1 in lst[:TOP_SHOW]:
            name = "W=%d k=%.2f hold=%d" % (k1[1], k1[2], k1[3])
            print("%-22s %6d %5d %5d %s %s %s %8.1f" %
                  (name, s1[0], res[k1]["coins"], res[k1]["prof"], fmt(s1[1]), fmt(bc[k1[3]]), fmt(edge), s1[3]))
            rows.append([sc_name, name, s1[0], res[k1]["coins"], res[k1]["prof"],
                         "%.3f" % s1[1], "%.3f" % bc[k1[3]], "%.3f" % s1[2], "%.1f" % s1[3]])
    path = os.path.join(OUT_DIR, "tvl_short.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["pair", "setting", "n", "coins", "prof", "avg", "avg_control_or_base", "med", "worst"])
        for r in rows:
            wr.writerow(r)
    print("")
    print("Saved: " + path)


def get_text(url):
    last = None
    for k in range(5):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=60) as r:
                return r.read().decode("utf-8", "replace")
        except Exception as e:
            last = e
            time.sleep(2 * (k + 1))
    raise RuntimeError("request failed: " + url + " " + str(last))


def download_raw(ids, groups, path):
    # Raw v2 download: full TVL series, full DefiLlama price series, and why a coin is unusable.
    done = load_cache(path)
    f = open(path, "a")
    failed = 0
    total = len(ids)
    t0 = time.time()
    for k, gid in enumerate(ids):
        if gid in done:
            continue
        if MAX_MINUTES and (time.time() - t0) > MAX_MINUTES * 60:
            print("Time budget reached. Run again to continue.")
            break
        try:
            tv = {}
            for slug in groups[gid]["slugs"]:
                for day, v in protocol_tvl_days(slug).items():
                    tv[day] = tv.get(day, 0.0) + v
                time.sleep(SLEEP)
            rec = {"id": gid, "sym": groups[gid].get("sym"), "cmc": groups[gid].get("cmc")}
            tvd = {}
            for day, v in tv.items():
                if v > 0:
                    tvd[day] = v
            if not tvd:
                rec["reason"] = "no_tvl"
            else:
                a = min(tvd)
                b = max(tvd)
                T = [None] * (b - a + 1)
                for day, v in tvd.items():
                    T[day - a] = float(int(v))
                rec["t0"] = a
                rec["T"] = T
                pr = coin_price_days(gid, a)
                prd = {}
                for day, v in pr.items():
                    if v > 0:
                        prd[day] = v
                if not prd:
                    rec["reason"] = "no_price"
                else:
                    p0 = min(prd)
                    p1 = max(prd)
                    P = [None] * (p1 - p0 + 1)
                    for day, v in prd.items():
                        P[day - p0] = float("%.8g" % v)
                    rec["p0"] = p0
                    rec["P"] = P
                    rec["reason"] = ""
        except RuntimeError:
            failed += 1
            print("[%d/%d] %s FAILED (will retry next run)" % (k + 1, total, gid))
            continue
        f.write(json.dumps(rec) + "\n")
        f.flush()
        done[gid] = rec
        print("[%d/%d] %s %s" % (k + 1, total, gid, rec.get("reason") or "ok"))
    f.close()
    if failed:
        print("Failed coins: %d. Run again to retry them." % failed)


def cmc_days(cid, first_day, last_day):
    # day index d+1 gets the close and market cap of the candle of day d (no look-ahead)
    out = {}
    start = first_day - 1
    while start <= last_day:
        end = min(start + CMC_CHUNK_DAYS, last_day)
        url = ("https://api.coinmarketcap.com/data-api/v3/cryptocurrency/historical"
               "?id=%s&convertId=2781&timeStart=%d&timeEnd=%d"
               % (cid, start * 86400, (end + 1) * 86400 - 1))
        d = get_json(url)
        quotes = ((d or {}).get("data") or {}).get("quotes") or []
        for q in quotes:
            qq = q.get("quote") or {}
            mc = qq.get("marketCap")
            cl = qq.get("close")
            to = q.get("timeOpen")
            if to and (cl or mc):
                out[parse_day(to) + 1] = (float(cl) if cl else None, float(mc) if mc else None)
        start = end + 1
        time.sleep(SLEEP)
    return out


def cmc_all(ids, groups, rawdone, path):
    done = load_cache(path)
    f = open(path, "a")
    failed = 0
    nocmc = 0
    total = len(ids)
    t0 = time.time()
    for k, gid in enumerate(ids):
        rec = rawdone.get(gid)
        if not rec or "T" not in rec or gid in done:
            continue
        cid = groups[gid].get("cmc") or rec.get("cmc")
        if not cid:
            nocmc += 1
            continue
        if MAX_MINUTES and (time.time() - t0) > MAX_MINUTES * 60:
            print("Time budget reached. Run again to continue.")
            break
        try:
            n = len(rec["T"])
            c0 = rec["t0"]
            days = cmc_days(cid, c0, c0 + n - 1)
        except RuntimeError:
            failed += 1
            print("[%d/%d] %s FAILED (will retry next run)" % (k + 1, total, gid))
            continue
        CP = [None] * n
        CM = [None] * n
        cnt = 0
        for day, (cl, mc) in days.items():
            i = day - c0
            if 0 <= i < n:
                if cl:
                    CP[i] = float("%.8g" % cl)
                if mc:
                    CM[i] = float("%.8g" % mc)
                cnt += 1
        out = {"id": gid, "c0": c0, "CP": CP, "CM": CM} if cnt >= 30 else {"id": gid, "skip": 1}
        f.write(json.dumps(out) + "\n")
        f.flush()
        print("[%d/%d] %s CoinMarketCap days: %d" % (k + 1, total, gid, cnt))
    f.close()
    print("Coins without a CoinMarketCap id: %d" % nocmc)
    if failed:
        print("Failed coins: %d. Run again to retry them." % failed)


def assemble(raw, cmc):
    # Builds records like the old cache: id, d0, P, T (+ src, sym) and a market cap dict.
    recs = []
    mcaps = {}
    for gid, r in raw.items():
        if "T" not in r:
            continue
        t0 = r["t0"]
        T = r["T"]
        n = len(T)
        Pdl = [None] * n
        if r.get("P"):
            off = r["p0"] - t0
            for j, v in enumerate(r["P"]):
                i = j + off
                if v is not None and 0 <= i < n:
                    Pdl[i] = v
        c = cmc.get(gid)
        Pc = None
        M = None
        if c and not c.get("skip") and len(c["CP"]) == n:
            Pc = c["CP"]
            M = c["CM"]
        ndl = sum(1 for v in Pdl if v is not None)
        P = Pdl
        src = "dl"
        if Pc is not None:
            nc = sum(1 for v in Pc if v is not None)
            if ndl == 0 and nc > 0:
                P = Pc
                src = "cmc"
            elif ndl > 0 and nc > 0:
                lr = []
                for i in range(n):
                    if Pc[i] is not None and Pdl[i] is not None:
                        lr.append(math.log(Pc[i] / Pdl[i]))
                if len(lr) >= 30:
                    lr.sort()
                    if abs(lr[len(lr) // 2]) < math.log(1.25):
                        P = [Pdl[i] if Pdl[i] is not None else Pc[i] for i in range(n)]
                        src = "merged"
                elif ndl < MIN_COMMON_DAYS and nc >= MIN_COMMON_DAYS:
                    P = Pc
                    src = "cmc"
        recs.append({"id": gid, "d0": t0, "P": P, "T": T, "src": src, "sym": r.get("sym")})
        if M is not None:
            mcaps[gid] = {"id": gid, "M": M}
    return recs, mcaps


def load_data():
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    cmc_path = os.path.join(OUT_DIR, "tvl_cmc.jsonl")
    if os.path.exists(raw_path):
        raw = load_cache(raw_path)
        cmc = load_cache(cmc_path) if os.path.exists(cmc_path) else {}
        recs, mcaps = assemble(raw, cmc)
        print("Data: v2 raw file (%d coins with TVL, %d with CoinMarketCap data)" % (len(recs), len(mcaps)))
        return recs, mcaps
    cache_path = os.path.join(OUT_DIR, "tvl_cache.jsonl")
    mcap_path = os.path.join(OUT_DIR, "tvl_mcap.jsonl")
    if not os.path.exists(cache_path):
        print("No data file found in " + OUT_DIR + " (tvl_raw.jsonl or tvl_cache.jsonl).")
        return None, None
    mcaps = load_cache(mcap_path) if os.path.exists(mcap_path) else {}
    print("Data: older cache file tvl_cache.jsonl")
    return list(load_cache(cache_path).values()), mcaps


def year_of(day):
    return datetime.date.fromordinal(day + 719163).year


def coverage_mode():
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    cmc_path = os.path.join(OUT_DIR, "tvl_cmc.jsonl")
    if not os.path.exists(raw_path):
        print("tvl_raw.jsonl not found. Run the (new) download mode first.")
        return
    raw = load_cache(raw_path)
    cmc = load_cache(cmc_path) if os.path.exists(cmc_path) else {}
    cnt = collections.Counter()
    ty = collections.Counter()
    py = collections.Counter()
    ncid = 0
    for r in raw.values():
        if "T" not in r:
            cnt["no TVL at all"] += 1
        elif "P" not in r:
            cnt["TVL but no price (DefiLlama)"] += 1
        else:
            cnt["TVL and price"] += 1
        if "T" in r:
            ty[year_of(r["t0"])] += 1
        if "P" in r:
            py[year_of(r["p0"])] += 1
        if r.get("cmc"):
            ncid += 1
    print("")
    print("COVERAGE | coins in the raw file: %d | with a CoinMarketCap id: %d | CoinMarketCap data downloaded: %d"
          % (len(raw), ncid, sum(1 for c in cmc.values() if not c.get("skip"))))
    for k, v in cnt.most_common():
        print("  %-32s %5d" % (k, v))
    print("First TVL day by year (coins):   " + "  ".join("%d:%d" % (y, c) for y, c in sorted(ty.items())))
    print("First price day by year (coins): " + "  ".join("%d:%d" % (y, c) for y, c in sorted(py.items())))
    recs, mcaps = assemble(raw, cmc)
    used = 0
    src = collections.Counter()
    first = None
    last = None
    days_year = collections.Counter()
    short = 0
    for rec in recs:
        P, removed = clean_price(rec["P"])
        idx = [i for i, v in enumerate(P) if v is not None]
        if len(idx) < MIN_COMMON_DAYS:
            short += 1
            continue
        used += 1
        src[rec["src"]] += 1
        a = rec["d0"] + idx[0]
        b = rec["d0"] + idx[-1]
        first = a if first is None else min(first, a)
        last = b if last is None else max(last, b)
        for i in idx:
            days_year[year_of(rec["d0"] + i)] += 1
    print("")
    print("After assembling (price source rule: DefiLlama, CoinMarketCap fills gaps if the two agree):")
    print("  usable coins (>= %d days): %d | with TVL but too few price days: %d" % (MIN_COMMON_DAYS, used, short))
    print("  price source: " + "  ".join("%s:%d" % (k, v) for k, v in src.most_common()))
    if first is not None:
        print("  first day: %s | last day: %s" % (datetime.date.fromordinal(first + 719163),
                                                  datetime.date.fromordinal(last + 719163)))
        tot = sum(days_year.values())
        print("  coin-days share by year: " + "  ".join("%d:%.1f%%" % (y, 100.0 * c / tot) for y, c in sorted(days_year.items())))


S3_BASE = "https://s3-ap-northeast-1.amazonaws.com/data.binance.vision"
FUT_FILE_NAME = "futures_list.json"


def s3_list(prefix, delim):
    prefs = []
    keys = []
    marker = ""
    while True:
        url = S3_BASE + "?prefix=" + prefix
        if delim:
            url += "&delimiter=" + delim
        if marker:
            url += "&marker=" + marker
        xml = get_text(url)
        prefs += re.findall(r"<CommonPrefixes><Prefix>([^<]+)</Prefix></CommonPrefixes>", xml)
        ks = re.findall(r"<Key>([^<]+)</Key>", xml)
        keys += ks
        if "<IsTruncated>true</IsTruncated>" not in xml:
            break
        nm = re.search(r"<NextMarker>([^<]+)</NextMarker>", xml)
        if nm:
            marker = nm.group(1)
        elif ks:
            marker = ks[-1]
        elif prefs:
            marker = prefs[-1]
        else:
            break
    return prefs, keys


def futures_build(path):
    base = "data/futures/um/monthly/klines/"
    prefs, keys = s3_list(base, "/")
    syms = [p.rstrip("/").split("/")[-1] for p in prefs]
    syms = [x for x in syms if re.match(r"^[A-Z0-9]+USDT$", x)]
    print("USDT perpetual symbols found: %d" % len(syms))
    out = {}
    for k, sy in enumerate(syms):
        p2, ks = s3_list(base + sy + "/1d/", "")
        zips = sorted(x for x in ks if x.endswith(".zip"))
        if not zips:
            continue
        mm = re.search(r"-(\d{4})-(\d{2})\.zip$", zips[0])
        if not mm:
            continue
        day = datetime.date(int(mm.group(1)), int(mm.group(2)), 1).toordinal() - 719163
        b = sy[:-4]
        names = [b]
        m2 = re.match(r"^(?:1000000|100000|10000|1000|1M)(.+)$", b)
        if m2:
            names.append(m2.group(1))
        for nm in names:
            if nm not in out or day < out[nm]:
                out[nm] = day
        time.sleep(0.05)
    if not out:
        print("Nothing found. The Binance public data address may have changed. Stopping.")
        return
    with open(path, "w") as f:
        json.dump(out, f)
    print("Saved %d coin names to %s" % (len(out), path))


def load_futures():
    path = os.path.join(OUT_DIR, FUT_FILE_NAME)
    if not os.path.exists(path):
        return None
    with open(path) as f:
        return json.load(f)


def probe_mode():
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    if not os.path.exists(raw_path):
        print("tvl_raw.jsonl not found.")
        return
    raw = load_cache(raw_path)
    ids, groups = load_groups()
    bad = [g for g in ids if g in raw and "T" not in raw[g]]
    n_probe = 60
    print("coins with no usable TVL in the raw file: %d | probing a sample of %d" % (len(bad), min(n_probe, len(bad))))
    step = max(1, len(bad) // n_probe)
    sample = bad[::step][:n_probe]
    pat = collections.Counter()
    nocat = collections.Counter()
    for gid in sample:
        slug = groups[gid]["slugs"][0]
        try:
            d = get_json("https://api.llama.fi/protocol/" + slug)
        except RuntimeError:
            pat["request failed"] += 1
            print("%-30s request failed" % slug)
            continue
        if not d:
            pat["endpoint returned nothing"] += 1
            print("%-30s endpoint returned nothing" % slug)
            continue
        arr = d.get("tvl") or []
        top = len(arr)
        parts = []
        normal = 0
        excl_pos = False
        for k, v in (d.get("chainTvls") or {}).items():
            series = (v or {}).get("tvl") or []
            if series:
                parts.append("%s:%d" % (k, len(series)))
                if "-" not in k and k not in SKIP_KEYS:
                    normal += 1
                elif any(float(r.get("totalLiquidityUSD") or 0) > 0 for r in series):
                    excl_pos = True
        if top:
            if any(float(r.get("totalLiquidityUSD") or 0) > 0 for r in arr):
                p = "top-level TVL has positive values (unexpected)"
            elif excl_pos:
                p = "main TVL is zero, but staking/pool2/borrowed series have positive values"
            else:
                p = "every series is zero (no value ever recorded)"
        elif not parts:
            p = "no TVL series anywhere in the answer"
            nocat[str(d.get("category"))] += 1
        elif normal == 0:
            p = "TVL only under excluded keys (staking/borrowed/pool2/...)"
        else:
            p = "chain series exist but were not used (unexpected)"
        pat[p] += 1
        print("%-30s %-14s top=%-4d %s" % (slug, str(d.get("category"))[:14], top, ",".join(parts)[:70]))
        time.sleep(SLEEP)
    print("")
    for k, v in pat.most_common():
        print("  %3d  %s" % (v, k))
    if nocat:
        print("categories of the no-series group: " + ", ".join("%s:%d" % (k, v) for k, v in nocat.most_common()))


def futures_check():
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    fut = load_futures()
    if fut is None or not os.path.exists(raw_path):
        print("Needs tvl_raw.jsonl and futures_list.json.")
        return
    raw = load_cache(raw_path)
    by_sym = collections.defaultdict(list)
    for gid, r in raw.items():
        sym = (r.get("sym") or "").upper()
        if sym and sym in fut and "T" in r:
            peak = max(v for v in r["T"] if v is not None)
            by_sym[sym].append((gid, peak))
    uniq = [x for x, l in by_sym.items() if len(l) == 1]
    amb = [x for x, l in by_sym.items() if len(l) > 1]
    print("Futures tickers matched to at least one coin: %d" % len(by_sym))
    print("  matched to exactly one coin: %d" % len(uniq))
    print("  matched to several coins (ambiguous): %d" % len(amb))
    path = os.path.join(OUT_DIR, "futures_match.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["ticker", "gecko_id", "peak_tvl", "futures_first_month", "ambiguous"])
        for sym, lst in sorted(by_sym.items()):
            for gid, peak in sorted(lst, key=lambda t: -t[1]):
                wr.writerow([sym, gid, int(peak), datetime.date.fromordinal(fut[sym] + 719163).isoformat(),
                             "yes" if len(lst) > 1 else "no"])
    print("Saved: " + path)
    print("")
    print("Ambiguous tickers (largest peak TVL first is the likely real one):")
    for sym in sorted(amb)[:40]:
        lst = sorted(by_sym[sym], key=lambda t: -t[1])
        print("  %-10s %s" % (sym, "  ".join("%s(%.0f)" % (g, p) for g, p in lst[:4])))


STAB_SPLIT = datetime.date(2024, 1, 1).toordinal() - 719163


def run_stab(sig, P, H, d0, short, mm, acc, g):
    n = len(P)
    i = 0
    lim = n - 1 - H
    while i < lim:
        if sig[i]:
            pe = P[i + 1]
            px = P[i + 1 + H]
            if pe is not None and px is not None:
                if short:
                    r = (1 - FEE) - (px / pe) * (1 + FEE)
                else:
                    r = px * (1 - FEE) / (pe * (1 + FEE)) - 1
                day = d0 + i + 1
                x = r - mm.get(day, 0.0)
                acc[0] += 1
                acc[1] += r
                acc[2] += x
                if day < STAB_SPLIT:
                    acc[3] += 1
                    acc[4] += r
                    acc[5] += x
                else:
                    acc[6] += 1
                    acc[7] += r
                    acc[8] += x
                acc[9 + g] += 1
                acc[12 + g] += r
                i += 1 + H
                continue
        i += 1


def _stab_core(recs, mcaps):
    coins = []
    for rec in recs:
        if rec.get("skip"):
            continue
        P, removed = clean_price(rec["P"])
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        tv = [v for v in rec["T"] if v is not None]
        if not tv:
            continue
        mrec = mcaps.get(rec["id"])
        M = None
        if mrec and not mrec.get("skip") and len(mrec["M"]) == len(P):
            M = mrec["M"]
        coins.append([rec["id"], rec["d0"], P, rec["T"], M, _median(tv), 0])
    if not coins:
        print("No coins for the stability report.")
        return None
    meds = sorted(c[5] for c in coins)
    t1 = meds[len(meds) // 3]
    t2 = meds[2 * len(meds) // 3]
    for c in coins:
        c[6] = 0 if c[5] <= t1 else (1 if c[5] <= t2 else 2)
    sums_l = {}
    sums_s = {}
    gb = {}
    for H in HOLDS:
        sums_l[H] = {}
        sums_s[H] = {}
        for nm in ("all", "m"):
            gb[(nm, H, "l")] = [[0, 0.0] for _ in range(3)]
            gb[(nm, H, "s")] = [[0, 0.0] for _ in range(3)]
    for cid, d0, P, T, M, med, g in coins:
        n = len(P)
        for H in HOLDS:
            for j in range(n - H):
                a = P[j]
                b = P[j + H]
                if a is not None and b is not None:
                    rl = b * (1 - FEE) / (a * (1 + FEE)) - 1
                    rs = (1 - FEE) - (b / a) * (1 + FEE)
                    day = d0 + j
                    e = sums_l[H].get(day)
                    if e is None:
                        sums_l[H][day] = [rl, 1]
                        sums_s[H][day] = [rs, 1]
                    else:
                        e[0] += rl
                        e[1] += 1
                        f2 = sums_s[H][day]
                        f2[0] += rs
                        f2[1] += 1
                    gb[("all", H, "l")][g][0] += 1
                    gb[("all", H, "l")][g][1] += rl
                    gb[("all", H, "s")][g][0] += 1
                    gb[("all", H, "s")][g][1] += rs
                    if M is not None:
                        gb[("m", H, "l")][g][0] += 1
                        gb[("m", H, "l")][g][1] += rl
                        gb[("m", H, "s")][g][0] += 1
                        gb[("m", H, "s")][g][1] += rs
    mean_l = {}
    mean_s = {}
    for H in HOLDS:
        mean_l[H] = dict((d, v[0] / v[1]) for d, v in sums_l[H].items())
        mean_s[H] = dict((d, v[0] / v[1]) for d, v in sums_s[H].items())
    agg = {}

    def acc_for(key):
        a = agg.get(key)
        if a is None:
            a = [0] * 15
            a = [0, 0.0, 0.0, 0, 0.0, 0.0, 0, 0.0, 0.0, 0, 0, 0, 0.0, 0.0, 0.0]
            agg[key] = a
        return a

    for cid, d0, P, T, M, med, g in coins:
        n = len(P)
        for N in A_LOOKBACKS:
            chg = [None] * n
            for i in range(N, n):
                if T[i] is not None and T[i - N] is not None:
                    chg[i] = T[i] / T[i - N] - 1
            for thr in A_THRESHOLDS:
                up = [(c is not None and c >= thr) for c in chg]
                dn = [(c is not None and c <= -thr) for c in chg]
                for H in HOLDS:
                    run_stab(up, P, H, d0, False, mean_l[H], acc_for(("A", N, thr, H)), g)
                    run_stab(dn, P, H, d0, True, mean_s[H], acc_for(("SA", N, thr, H)), g)
        R = [None] * n
        for i in range(n):
            if P[i] is not None and T[i] is not None:
                R[i] = math.log(P[i] / T[i])
        R2 = None
        if M is not None:
            R2 = [None] * n
            for i in range(n):
                if M[i] is not None and M[i] > 0 and T[i] is not None and T[i] > 0:
                    R2[i] = math.log(M[i] / T[i])
        for W in B_WINDOWS:
            Mb = roll_mean(R, W)
            Mc = roll_mean(R2, W) if R2 is not None else None
            for kf in B_FACTORS:
                lk = math.log(kf)
                cheap = [(R[i] is not None and Mb[i] is not None and R[i] <= Mb[i] + lk) for i in range(n)]
                dear = [(R[i] is not None and Mb[i] is not None and R[i] >= Mb[i] - lk) for i in range(n)]
                if Mc is not None:
                    cc = [(R2[i] is not None and Mc[i] is not None and R2[i] <= Mc[i] + lk) for i in range(n)]
                for H in HOLDS:
                    run_stab(cheap, P, H, d0, False, mean_l[H], acc_for(("B", W, kf, H)), g)
                    run_stab(dear, P, H, d0, True, mean_s[H], acc_for(("SB", W, kf, H)), g)
                    if Mc is not None:
                        run_stab(cheap, P, H, d0, False, mean_l[H], acc_for(("Bm", W, kf, H)), g)
                        run_stab(cc, P, H, d0, False, mean_l[H], acc_for(("C", W, kf, H)), g)
    return coins, agg, gb, t1, t2


def stability_report(recs, mcaps):
    res_ = _stab_core(recs, mcaps)
    if res_ is None:
        return
    coins, agg, gb, t1, t2 = res_
    print("")
    print("STABILITY | coins: %d | split date: 2024-01-01 | size cut points (median TVL, USD): %.0f and %.0f"
          % (len(coins), t1, t2))
    print("exc = trade return minus the average return of ALL coins entered the same day (removes market timing).")
    print("pre / post = entries before / from 2024-01-01. s / m / l = small / mid / large TVL third: avg minus that group's own base.")
    names = (("A", "LONG A: TVL rises"), ("B", "LONG B: price/TVL cheap"),
             ("C", "LONG C: real market cap/TVL cheap"), ("Bm", "LONG B on the same coins as C"),
             ("SA", "SHORT A: TVL falls"), ("SB", "SHORT B: price/TVL expensive"))
    csv_rows = []
    for sg, title in names:
        keys = [k for k in agg if k[0] == sg and agg[k][0] > 0]
        if not keys:
            continue
        short = sg in ("SA", "SB")
        rowsx = []
        for k in keys:
            a = agg[k]
            n_ = a[0]
            avg = 100.0 * a[1] / n_
            exc = 100.0 * a[2] / n_
            e_pre = 100.0 * a[5] / a[3] if a[3] else None
            e_post = 100.0 * a[8] / a[6] if a[6] else None
            nm = "m" if sg in ("C", "Bm") else "all"
            bgrp = gb[(nm, k[3], "s" if short else "l")]
            edges = []
            for gi in range(3):
                if a[9 + gi] >= 30 and bgrp[gi][0]:
                    edges.append(100.0 * a[12 + gi] / a[9 + gi] - 100.0 * bgrp[gi][1] / bgrp[gi][0])
                else:
                    edges.append(None)
            rowsx.append((exc, k, n_, avg, a[3], e_pre, a[6], e_post, a[9:12], edges))
        rowsx.sort(key=lambda t: -t[0])

        def nm_of(k):
            if sg in ("A", "SA"):
                return "N=%d thr=%d%% h=%d" % (k[1], int(round(k[2] * 100)), k[3])
            return "W=%d k=%.2f h=%d" % (k[1], k[2], k[3])
        print("")
        print("=== " + title + " : time split (top %d by exc) ===" % TOP_SHOW)
        print("%-20s %6s %6s %6s | %6s %6s | %6s %6s" % ("setting", "n", "avg", "exc", "n_pre", "exc_pre", "n_post", "exc_post"))
        for exc, k, n_, avg, npre, epre, npost, epost, ng, edges in rowsx[:TOP_SHOW]:
            print("%-20s %6d %6.2f %6.2f | %6d %s | %6d %s" % (nm_of(k), n_, avg, exc, npre, fmt(epre), npost, fmt(epost)))
        print("--- size groups (same rows) ---")
        print("%-20s %6s %6s %6s | %7s %7s %7s" % ("setting", "n_s", "n_m", "n_l", "edge_s", "edge_m", "edge_l"))
        for exc, k, n_, avg, npre, epre, npost, epost, ng, edges in rowsx[:TOP_SHOW]:
            print("%-20s %6d %6d %6d | %s %s %s" % (nm_of(k), ng[0], ng[1], ng[2], fmt(edges[0]), fmt(edges[1]), fmt(edges[2])))
        for exc, k, n_, avg, npre, epre, npost, epost, ng, edges in rowsx:
            csv_rows.append([sg, nm_of(k), n_, "%.3f" % avg, "%.3f" % exc, npre,
                             ("%.3f" % epre) if epre is not None else "", npost,
                             ("%.3f" % epost) if epost is not None else "", ng[0], ng[1], ng[2]] +
                            [("%.3f" % e) if e is not None else "" for e in edges])
    path = os.path.join(OUT_DIR, "tvl_stability.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["signal", "setting", "n", "avg", "exc", "n_pre", "exc_pre", "n_post", "exc_post",
                     "n_small", "n_mid", "n_large", "edge_small", "edge_mid", "edge_large"])
        for r in csv_rows:
            wr.writerow(r)
    print("")
    print("Saved: " + path)


def get_bytes(url):
    last = None
    for k in range(5):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=60) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            if e.code == 404 or (e.code == 403 and "data.binance.vision" in url):
                return None
            last = e
            time.sleep(2 * (k + 1))
        except Exception as e:
            last = e
            time.sleep(2 * (k + 1))
    raise RuntimeError("request failed: " + url + " " + str(last))


def eligible_bases(raw, fut):
    sym_count = collections.Counter((r.get("sym") or "").upper() for r in raw.values() if "T" in r)
    bases = set()
    for gid, r in raw.items():
        sym = (r.get("sym") or "").upper()
        if not sym or "T" not in r or sym not in fut or sym_count[sym] > 1:
            continue
        vals = [v for v in r["T"] if v is not None]
        if not vals:
            continue
        if FUT_MIN_PEAK_TVL and max(vals) < FUT_MIN_PEAK_TVL:
            continue
        bases.add(sym)
    return bases


def funding_build(path):
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    fut = load_futures()
    if fut is None or not os.path.exists(raw_path):
        print("Needs tvl_raw.jsonl and futures_list.json.")
        return
    bases = eligible_bases(load_cache(raw_path), fut)
    print("Eligible futures coins (unique ticker, peak TVL ok): %d" % len(bases))
    base_dir = "data/futures/um/monthly/fundingRate/"
    prefs, keys0 = s3_list(base_dir, "/")
    syms = [p.rstrip("/").split("/")[-1] for p in prefs]
    syms = [x for x in syms if re.match(r"^[A-Z0-9]+USDT$", x)]
    print("Symbols with funding files: %d" % len(syms))
    out = {}
    done = 0
    for sy in syms:
        b = sy[:-4]
        names = [b]
        m2 = re.match(r"^(?:1000000|100000|10000|1000|1M)(.+)$", b)
        if m2:
            names.append(m2.group(1))
        hit = [nm for nm in names if nm in bases]
        if not hit:
            continue
        p2, keys = s3_list(base_dir + sy + "/", "")
        days = {}
        for k in sorted(x for x in keys if x.endswith(".zip")):
            data = get_bytes(S3_BASE + "/" + k)
            if not data:
                continue
            try:
                zf = zipfile.ZipFile(io.BytesIO(data))
                for nm_ in zf.namelist():
                    txt = zf.read(nm_).decode("utf-8", "replace")
                    for line in txt.splitlines():
                        parts = line.strip().split(",")
                        if len(parts) < 3 or not parts[0].isdigit():
                            continue
                        day = int(parts[0]) // 86400000
                        days[str(day)] = days.get(str(day), 0.0) + float(parts[-1])
            except Exception:
                continue
            time.sleep(0.03)
        for nm in hit:
            out[nm] = days
        done += 1
        print("[%d] %s: %d days of funding" % (done, sy, len(days)))
    if not out:
        print("No funding data found. The Binance public data path may differ. Stopping.")
        return
    with open(path, "w") as f:
        json.dump(out, f)
    print("Saved funding for %d coin names to %s" % (len(out), path))


def load_funding():
    path = os.path.join(OUT_DIR, "funding.json")
    if not os.path.exists(path):
        return None
    with open(path) as f:
        raw = json.load(f)
    return dict((b, dict((int(d), v) for d, v in dd.items())) for b, dd in raw.items())


def simulate_portfolio(coins, entries, H, maxp, stop, slip, fmode, funding):
    # coins: list of dicts (d0, P, base). entries: entry day -> list of (tvl change, coin index).
    E0 = 100.0
    d_start = min(entries)
    d_end = max(c["d0"] + len(c["P"]) - 1 for c in coins)
    realized = 0.0
    open_pos = []
    curve = []
    trades = 0
    wins = 0
    util = 0.0
    for day in range(d_start, d_end + 1):
        still = []
        unreal = 0.0
        for pos in open_pos:
            ci, pe, N, eday, lastp = pos
            c = coins[ci]
            idx = day - c["d0"]
            p = c["P"][idx] if 0 <= idx < len(c["P"]) else None
            if p is None:
                p = lastp
            pos[4] = p
            if day > eday:
                if fmode == "actual":
                    realized += N * funding.get(c["base"], {}).get(day, 0.0)
                elif fmode == "assumed":
                    realized += N * PORT_ASSUMED_FUNDING
            ratio = p / pe
            close = False
            if ratio - 1.0 >= 1.0:
                ratio = 2.0
                close = True
            elif stop is not None and ratio - 1.0 >= stop:
                close = True
            elif day - eday >= H:
                close = True
            if close:
                pnl = N * (1 - ratio) - N * ratio * (FEE + slip)
                realized += pnl
                trades += 1
                if pnl > 0:
                    wins += 1
            else:
                still.append(pos)
                unreal += N * (1 - ratio)
        open_pos = still
        equity = E0 + realized + unreal
        cand = entries.get(day)
        if cand and equity > 0:
            cand.sort(key=lambda t: t[0])
            held = set(pos[0] for pos in open_pos)
            for chg, ci in cand:
                if len(open_pos) >= maxp:
                    break
                if ci in held:
                    continue
                c = coins[ci]
                p = c["P"][day - c["d0"]]
                N = equity / maxp
                open_pos.append([ci, p, N, day, p])
                held.add(ci)
                realized -= N * (FEE + slip)
        util += len(open_pos) / float(maxp)
        eq_end = E0 + realized + unreal
        curve.append((day, eq_end))
        if eq_end <= 0:
            break
    return curve, trades, wins, util / max(1, len(curve)), d_start, d_end


def curve_stats(curve, d_start, d_end):
    E0 = 100.0
    end = curve[-1][1]
    days = max(30, d_end - d_start + 1)
    if end > 0:
        ann = 100.0 * ((end / E0) ** (365.0 / days) - 1)
    else:
        ann = -100.0
    peak = E0
    dd = 0.0
    for day, e in curve:
        if e > peak:
            peak = e
        d_ = (peak - e) / peak if peak > 0 else 1.0
        if d_ > dd:
            dd = d_
    return 100.0 * (end / E0 - 1), ann, 100.0 * dd


def portfolio_mode(recs):
    fut = load_futures()
    if not fut:
        print("Needs futures_list.json (futures mode) and the raw data with tickers.")
        return
    funding = load_funding()
    sym_count = collections.Counter((r.get("sym") or "").upper() for r in recs)
    coins = []
    for rec in recs:
        sym = (rec.get("sym") or "").upper()
        if not sym or sym not in fut or sym_count[sym] > 1:
            continue
        P, removed = clean_price(rec["P"])
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        vals = [v for v in rec["T"] if v is not None]
        if not vals or (FUT_MIN_PEAK_TVL and max(vals) < FUT_MIN_PEAK_TVL):
            continue
        coins.append({"d0": rec["d0"], "P": P, "T": rec["T"], "base": sym,
                      "min_i": max(0, fut[sym] - rec["d0"])})
    print("")
    print("PORTFOLIO SIMULATION (short A on coins with Binance USDT futures) | coins: %d" % len(coins))
    if not coins:
        return
    if funding:
        have = sum(1 for c in coins if c["base"] in funding)
        print("Funding: real Binance funding rates found for %d of %d coins (missing days count as 0)." % (have, len(coins)))
        fmodes = [(None, "no funding"), ("actual", "real funding")]
    else:
        print("Funding: funding.json not found, so the funding column ASSUMES the short pays %.2f%% per day." %
              (-100 * PORT_ASSUMED_FUNDING))
        fmodes = [(None, "no funding"), ("assumed", "assumed funding")]
    print("1x margin: a position is sized equity/max_positions; liquidated at +100%% price rise; costs: fee %.2f%% + slippage per side." % (100 * FEE))
    print("Entries use the same rule as before: signal today, sell at tomorrow's price, exit after the hold or at the stop.")
    rows = []
    for (N, thr, H) in PORT_SETS:
        entries = {}
        for ci, c in enumerate(coins):
            P = c["P"]
            T = c["T"]
            n = len(P)
            for i in range(max(N, c["min_i"]), n - 1):
                if T[i] is not None and T[i - N] is not None and P[i + 1] is not None:
                    chg = T[i] / T[i - N] - 1
                    if chg <= -thr:
                        entries.setdefault(c["d0"] + i + 1, []).append((chg, ci))
        if not entries:
            continue
        for maxp in PORT_MAXP:
            for stop in PORT_STOPS:
                for slip in PORT_SLIP:
                    res = {}
                    for fm, fname in fmodes:
                        ent = dict((d, list(v)) for d, v in entries.items())
                        curve, trades, wins, util, d0_, d1_ = simulate_portfolio(coins, ent, H, maxp, stop, slip, fm, funding)
                        tot, ann, dd = curve_stats(curve, d0_, d1_)
                        res[fm] = (tot, ann, dd, trades, wins, util, curve, d0_, d1_)
                    a = res[None]
                    b = res[fmodes[1][0]]
                    rows.append({"set": "N=%d thr=%d%% h=%d" % (N, int(round(thr * 100)), H), "maxp": maxp,
                                 "stop": "none" if stop is None else "%d%%" % int(round(stop * 100)),
                                 "slip": slip, "trades": b[3], "win": 100.0 * b[4] / max(1, b[3]),
                                 "util": 100.0 * b[5], "ret_nf": a[0], "ret_f": b[0], "ann_f": b[1], "dd_f": b[2],
                                 "curve": b[6], "d0": b[7], "d1": b[8]})
    rows.sort(key=lambda r: -(r["ann_f"] / max(1.0, r["dd_f"])))
    first_day = min(r["d0"] for r in rows)
    last_day = max(r["d1"] for r in rows)
    print("")
    print("Period of the simulation: %s to %s (first entries come after each coin's futures listing)" %
          (datetime.date.fromordinal(first_day + 719163), datetime.date.fromordinal(last_day + 719163)))
    print("ret = total return %, ann = yearly rate %, dd = worst drop from a peak %, util = average share of slots in use.")
    print("%-18s %4s %5s %5s %6s %5s %5s | %8s %8s %7s %6s" %
          ("setting", "maxp", "stop", "slip%", "trades", "win%", "util%", "ret_nofd", "ret_fund", "ann_fd", "dd_fd"))
    for r in rows[:25]:
        print("%-18s %4d %5s %5.2f %6d %5.1f %5.1f | %8.1f %8.1f %7.1f %6.1f" %
              (r["set"], r["maxp"], r["stop"], 100 * r["slip"], r["trades"], r["win"], r["util"],
               r["ret_nf"], r["ret_f"], r["ann_f"], r["dd_f"]))
    print("(top 25 of %d runs, sorted by yearly rate / drawdown; all runs are in tvl_portfolio.csv)" % len(rows))
    print("")
    print("Year by year for the top 3 (with funding):")
    for r in rows[:3]:
        by = {}
        for day, e in r["curve"]:
            by[year_of(day)] = e
        prev = 100.0
        parts = []
        for y in sorted(by):
            parts.append("%d: %.1f%%" % (y, 100.0 * (by[y] / prev - 1)))
            prev = by[y]
        print("  %s maxp=%d stop=%s slip=%.2f%% -> %s" % (r["set"], r["maxp"], r["stop"], 100 * r["slip"], "  ".join(parts)))
    path = os.path.join(OUT_DIR, "tvl_portfolio.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["setting", "max_positions", "stop", "slippage", "trades", "win_pct", "util_pct",
                     "ret_no_funding", "ret_funding", "ann_funding", "maxdd_funding"])
        for r in rows:
            wr.writerow([r["set"], r["maxp"], r["stop"], r["slip"], r["trades"], "%.2f" % r["win"], "%.1f" % r["util"],
                         "%.2f" % r["ret_nf"], "%.2f" % r["ret_f"], "%.2f" % r["ann_f"], "%.2f" % r["dd_f"]])
    print("")
    print("Saved: " + path)


HORIZONS = [30, 45, 60, 90, 120]
HZ_SETS = [("SA", 30, 0.30), ("SA", 30, 0.20), ("SA", 14, 0.30), ("SA", 30, 0.10),
           ("A", 30, 0.30), ("B", 60, 0.50), ("B", 90, 0.50), ("SB", 90, 0.70)]
SL_SETS = [(30, 0.30, 30), (30, 0.20, 30), (30, 0.10, 30), (14, 0.30, 30), (30, 0.30, 60)]
SL_GRID = [0.10, 0.15, 0.20, 0.30, 0.40, 0.50, 0.75, 1.00]


def horizon_mode(recs, mcaps):
    global HOLDS
    old = HOLDS
    HOLDS = list(HORIZONS)
    try:
        res_ = _stab_core(recs, mcaps)
    finally:
        HOLDS = old
    if res_ is None:
        return
    coins, agg, gb, t1, t2 = res_
    print("")
    print("HORIZON TEST | coins: %d | holds: %s days | fee per side: %.2f%%" % (len(coins), HORIZONS, FEE * 100))
    print("base = mean return of the same trade on ANY day; exc = minus the same-day average of all coins; pre/post = before/from 2024-01-01.")
    print("Longer holds lose the most recent signals (their exit is after the data ends), so n and the post column get smaller.")
    for sg, p1, p2 in HZ_SETS:
        short = sg in ("SA", "SB")
        if sg in ("A", "SA"):
            name = "%s: TVL lookback %d days, change %d%%" % (sg, p1, int(round(p2 * 100)))
        else:
            name = "%s: window %d days, factor %.2f" % (sg, p1, p2)
        print("")
        print("=== " + name + " ===")
        print("%5s %7s %7s %7s %7s | %6s %6s | %6s %6s | %7s %7s %7s" %
              ("hold", "n", "avg", "base", "exc", "n_pre", "e_pre", "n_post", "e_post", "edge_s", "edge_m", "edge_l"))
        for H in HORIZONS:
            a = agg.get((sg, p1, p2, H))
            if not a or a[0] == 0:
                print("%5d  no trades" % H)
                continue
            bg = gb[("all", H, "s" if short else "l")]
            tot_n = sum(x[0] for x in bg)
            tot_s = sum(x[1] for x in bg)
            base = 100.0 * tot_s / tot_n if tot_n else 0.0
            avg = 100.0 * a[1] / a[0]
            exc = 100.0 * a[2] / a[0]
            epre = 100.0 * a[5] / a[3] if a[3] else None
            epost = 100.0 * a[8] / a[6] if a[6] else None
            edges = []
            for gi in range(3):
                if a[9 + gi] >= 30 and bg[gi][0]:
                    edges.append(100.0 * a[12 + gi] / a[9 + gi] - 100.0 * bg[gi][1] / bg[gi][0])
                else:
                    edges.append(None)
            print("%5d %7d %7.2f %7.2f %7.2f | %6d %s | %6d %s | %s %s %s" %
                  (H, a[0], avg, base, exc, a[3], fmt(epre), a[6], fmt(epost), fmt(edges[0]), fmt(edges[1]), fmt(edges[2])))


def _quant(sv, q):
    if not sv:
        return 0.0
    return sv[min(len(sv) - 1, int(q * (len(sv) - 1)))]


def _mode_center(vals, width):
    if not vals:
        return 0.0
    c = collections.Counter(int(math.floor(v / width)) for v in vals)
    k = c.most_common(1)[0][0]
    return (k + 0.5) * width


def _mean_std(vals):
    n = len(vals)
    if n == 0:
        return 0.0, 0.0
    mu = sum(vals) / n
    var = sum((v - mu) ** 2 for v in vals) / n
    return mu, math.sqrt(var)


def path_scan(P, e, H, grid):
    # entry at P[e]; returns (max rise, [exit ratio per stop or None]) over days 1..H
    pe = P[e]
    mae = 0.0
    ex = [None] * len(grid)
    for d in range(1, H + 1):
        p = P[e + d]
        if p is None:
            continue
        r = p / pe - 1.0
        if r > mae:
            mae = r
        for k in range(len(grid)):
            if ex[k] is None:
                if r >= grid[k]:
                    ex[k] = p / pe
                else:
                    break
    return mae, ex


def stop_returns(pe, px, ex, grid):
    # closeFill: exit at the first daily close beyond the stop, loss capped at liquidation (+100%).
    # levelFill: exit exactly at the stop level (best case, no gaps). The last grid value is liquidation only.
    rc = []
    rl = []
    last = len(grid) - 1
    for k in range(len(grid)):
        if ex[k] is not None:
            ratio_c = min(ex[k], 2.0)
            ratio_l = 1.0 + grid[k] if k < last else 2.0
        else:
            ratio_c = min(px / pe, 2.0)
            ratio_l = ratio_c
        rc.append((1 - FEE) - ratio_c * (1 + FEE))
        rl.append((1 - FEE) - ratio_l * (1 + FEE))
    return rc, rl


def stoploss_mode(recs):
    fut = load_futures()
    sym_count = collections.Counter((r.get("sym") or "").upper() for r in recs)

    def sel_all(rec):
        return 0

    def sel_fut(rec):
        if not fut:
            return None
        sym = (rec.get("sym") or "").upper()
        if not sym or sym not in fut or sym_count[sym] > 1:
            return None
        vals = [v for v in rec["T"] if v is not None]
        if not vals or (FUT_MIN_PEAK_TVL and max(vals) < FUT_MIN_PEAK_TVL):
            return None
        return max(0, fut[sym] - rec["d0"])
    groups = [("ALL COINS", sel_all)]
    if fut:
        groups.append(("FUTURES COINS (unique ticker, peak TVL ok)", sel_fut))
    grid = SL_GRID
    print("")
    print("STOP-LOSS STUDY for short A | stops are checked on DAILY CLOSES (a real stop can trigger inside the day).")
    print("adverse move = highest rise of the price above the entry during the hold. Stop 100%% row = liquidation only.".replace("%%", "%"))
    print("avg/std = average return divided by its spread. edge = avg minus the same stop applied to ANY-day shorts.")
    for gname, sel in groups:
        prep = []
        for rec in recs:
            if rec.get("skip"):
                continue
            min_i = sel(rec)
            if min_i is None:
                continue
            P, removed = clean_price(rec["P"])
            if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
                continue
            prep.append((rec["d0"], P, rec["T"], min_i))
        print("")
        print("######## %s | coins: %d ########" % (gname, len(prep)))
        base_cache = {}
        for (N, thr, H) in SL_SETS:
            if H not in base_cache:
                bs = [0.0] * len(grid)
                bc = 0
                for d0, P, T, min_i in prep:
                    n = len(P)
                    for j in range(min_i, n - H):
                        pe = P[j]
                        px = P[j + H]
                        if pe is None or px is None:
                            continue
                        mae, ex = path_scan(P, j, H, grid)
                        rr, rr_l = stop_returns(pe, px, ex, grid)
                        for k in range(len(grid)):
                            bs[k] += rr[k]
                        bc += 1
                base_cache[H] = [x / bc for x in bs] if bc else [0.0] * len(grid)
            base = base_cache[H]
            trades = []
            for d0, P, T, min_i in prep:
                n = len(P)
                chg = [None] * n
                for i in range(N, n):
                    if T[i] is not None and T[i - N] is not None:
                        chg[i] = T[i] / T[i - N] - 1
                i = max(0, min_i)
                lim = n - 1 - H
                while i < lim:
                    if chg[i] is not None and chg[i] <= -thr:
                        e = i + 1
                        pe = P[e]
                        px = P[e + H]
                        if pe is not None and px is not None:
                            mae, ex = path_scan(P, e, H, grid)
                            rc_, rl_ = stop_returns(pe, px, ex, grid)
                            trades.append((d0 + e, mae, rc_, (1 - FEE) - (px / pe) * (1 + FEE), rl_))
                            i += 1 + H
                            continue
                    i += 1
            print("")
            print("=== short A: TVL fall %d%% over %d days, hold %d days | %s | trades: %d ===" %
                  (int(round(thr * 100)), N, H, gname.split(" (")[0], len(trades)))
            if len(trades) < 30:
                print("  too few trades")
                continue
            mae_s = sorted(100.0 * t[1] for t in trades)
            mu, sd = _mean_std(mae_s)
            q1, q3 = _quant(mae_s, 0.25), _quant(mae_s, 0.75)
            print("adverse move %%: mean %.1f  median %.1f  mode %.1f  std %.1f  IQR %.1f | p90 %.1f  p95 %.1f  p99 %.1f" %
                  (mu, _quant(mae_s, 0.5), _mode_center(mae_s, 2.5), sd, q3 - q1,
                   _quant(mae_s, 0.9), _quant(mae_s, 0.95), _quant(mae_s, 0.99)))
            print("share of trades whose price rose at least:  10%%: %.1f  20%%: %.1f  50%%: %.1f  100%%: %.1f" %
                  tuple(100.0 * sum(1 for t in trades if t[1] >= x) / len(trades) for x in (0.1, 0.2, 0.5, 1.0)))
            last = [100.0 * t[2][-1] for t in trades]
            ls = sorted(last)
            mu2, sd2 = _mean_std(ls)
            print("return %% (liquidation only): mean %.2f  median %.2f  mode %.1f  std %.1f  IQR %.1f" %
                  (mu2, _quant(ls, 0.5), _mode_center(ls, 5.0), sd2, _quant(ls, 0.75) - _quant(ls, 0.25)))
            print("%6s %6s %7s %7s %7s %7s %8s %7s | %7s %7s" %
                  ("stop", "hit%", "avg_cls", "avg_lvl", "med", "std", "avg/std", "edge", "pre", "post"))
            print("(avg_cls = exit at the first daily close beyond the stop, loss capped at -100%; avg_lvl = exit exactly at the stop level)")
            pre = [t for t in trades if t[0] < STAB_SPLIT]
            post = [t for t in trades if t[0] >= STAB_SPLIT]
            stats = []
            for k, sv in enumerate(grid):
                rk = [100.0 * t[2][k] for t in trades]
                mu_k, sd_k = _mean_std(rk)
                med_k = _quant(sorted(rk), 0.5)
                hit = 100.0 * sum(1 for t in trades if t[1] >= sv) / len(trades)
                a_pre = sum(100.0 * t[2][k] for t in pre) / len(pre) if pre else None
                a_post = sum(100.0 * t[2][k] for t in post) / len(post) if post else None
                edge = mu_k - 100.0 * base[k]
                stats.append((sv, hit, mu_k, med_k, sd_k, edge, a_pre, a_post))
                label = "%d%%" % int(round(sv * 100)) if k < len(grid) - 1 else "liq"
                avg_l = sum(100.0 * t[4][k] for t in trades) / len(trades)
                print("%6s %6.1f %7.2f %7.2f %7.2f %7.1f %8.3f %7.2f | %s %s" %
                      (label, hit, mu_k, avg_l, med_k, sd_k, mu_k / sd_k if sd_k else 0.0, edge, fmt(a_pre), fmt(a_post)))
            if pre and post:
                best = max(stats, key=lambda t: t[6] if t[6] is not None else -1e9)
                bestpost = max(stats, key=lambda t: t[7] if t[7] is not None else -1e9)
                liq = stats[-1]
                print("best stop chosen on pre-2024 trades: %s -> pre %.2f, post %.2f (liquidation-only post: %.2f; best possible post, looking ahead: stop %d%% = %.2f)" %
                      ("liq" if best[0] >= 1.0 else "%d%%" % int(round(best[0] * 100)), best[6], best[7], liq[7],
                       int(round(bestpost[0] * 100)), bestpost[7]))


EX_SETS = [(30, 0.30, 30), (30, 0.30, 45), (30, 0.30, 60), (14, 0.30, 60)]
EX_STOPS = [None, 0.2, 0.3, 0.5]
EX_TRAILS = [None, (0.0, 0.3), (0.0, 0.5), (0.2, 0.15), (0.2, 0.3), (0.3, 0.2)]   # (profit needed before it starts, distance)
EX_TARGETS = [None, 0.3, 0.5, 0.7]


def exit_sim(path, S, TR, T):
    # path: price ratio to the entry for days 1..H (None = missing). Returns (conservative ratio, optimistic ratio).
    # conservative: stop and trailing stop exit at the first daily close beyond the level (loss capped at +100%).
    # optimistic: they exit exactly at their level. A target always exits at its level. Liquidation at +100%.
    m_ = 1.0
    last = None
    A, Y = TR if TR else (None, None)
    for r in path:
        if r is None:
            continue
        last = r
        if S is not None and r >= 1 + S:
            return min(r, 2.0), 1 + S
        if TR is not None and (1 - m_) >= A and r >= m_ * (1 + Y):
            return min(r, 2.0), m_ * (1 + Y)
        if r >= 2.0:
            return 2.0, 2.0
        if T is not None and r <= 1 - T:
            return 1 - T, 1 - T
        if r < m_:
            m_ = r
    f = path[-1] if path[-1] is not None else last
    return min(f, 2.0), min(f, 2.0)


def exit_name(S, TR, T):
    a = "stop %d%%" % int(round(S * 100)) if S else "no stop"
    if TR:
        b = "trailing %d%%" % int(round(TR[1] * 100))
        if TR[0]:
            b += " after %d%% profit" % int(round(TR[0] * 100))
    else:
        b = "no trailing"
    c = "target %d%%" % int(round(T * 100)) if T else "no target"
    return a + " + " + b + " + " + c


def exits_mode(recs):
    fut = load_futures()
    sym_count = collections.Counter((r.get("sym") or "").upper() for r in recs)

    def sel_all(rec):
        return 0

    def sel_fut(rec):
        if not fut:
            return None
        sym = (rec.get("sym") or "").upper()
        if not sym or sym not in fut or sym_count[sym] > 1:
            return None
        vals = [v for v in rec["T"] if v is not None]
        if not vals or (FUT_MIN_PEAK_TVL and max(vals) < FUT_MIN_PEAK_TVL):
            return None
        return max(0, fut[sym] - rec["d0"])
    groups = [("ALL COINS", sel_all)]
    if fut:
        groups.append(("FUTURES COINS (unique ticker, peak TVL ok)", sel_fut))
    print("")
    print("EXIT RULES for short A | leverage 1x (liquidation at +100%%) | fee %.2f%% per side | no funding, daily closes only" % (FEE * 100))
    print("cons = stop and trailing stop exit at the first daily close beyond the level; opt = they exit exactly at the level.")
    print("A target always exits at its level. min = the smaller of cons and opt (the ranking key). pre/post use cons.")
    for gname, sel in groups:
        prep = []
        for rec in recs:
            if rec.get("skip"):
                continue
            min_i = sel(rec)
            if min_i is None:
                continue
            P, removed = clean_price(rec["P"])
            if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
                continue
            prep.append((rec["d0"], P, rec["T"], min_i))
        print("")
        print("######## %s | coins: %d ########" % (gname, len(prep)))
        for (N, thr, H) in EX_SETS:
            tr = []
            for d0, P, T, min_i in prep:
                n = len(P)
                chg = [None] * n
                for i in range(N, n):
                    if T[i] is not None and T[i - N] is not None:
                        chg[i] = T[i] / T[i - N] - 1
                i = max(0, min_i)
                lim = n - 1 - H
                while i < lim:
                    if chg[i] is not None and chg[i] <= -thr:
                        e = i + 1
                        pe = P[e]
                        px = P[e + H]
                        if pe is not None and px is not None:
                            path = [(P[e + d] / pe if P[e + d] is not None else None) for d in range(1, H + 1)]
                            tr.append((d0 + e, path))
                            i += 1 + H
                            continue
                    i += 1
            print("")
            print("=== short A: TVL fall %d%% over %d days, hold %d days | %s | trades: %d ===" %
                  (int(round(thr * 100)), N, H, gname.split(" (")[0], len(tr)))
            if len(tr) < 30:
                print("  too few trades")
                continue
            rows = []
            for S in EX_STOPS:
                for TR in EX_TRAILS:
                    for T in EX_TARGETS:
                        cs = []
                        os_ = []
                        pre = []
                        post = []
                        for day, path in tr:
                            c, o = exit_sim(path, S, TR, T)
                            rc = (1 - FEE) - c * (1 + FEE)
                            ro = (1 - FEE) - o * (1 + FEE)
                            cs.append(rc)
                            os_.append(ro)
                            (pre if day < STAB_SPLIT else post).append(rc)
                        ac = 100.0 * sum(cs) / len(cs)
                        ao = 100.0 * sum(os_) / len(os_)
                        ap = 100.0 * sum(pre) / len(pre) if pre else None
                        aq = 100.0 * sum(post) / len(post) if post else None
                        rows.append((min(ac, ao), ac, ao, ap, aq, S, TR, T))
            base = [r for r in rows if r[5] is None and r[6] is None and r[7] is None][0]
            print("none: cons %.2f opt %.2f pre %s post %s" % (base[1], base[2], fmt(base[3]).strip(), fmt(base[4]).strip()))
            print("%-58s %7s %7s %7s | %7s %7s" % ("rule", "min", "cons", "opt", "pre", "post"))
            srt = sorted(rows, key=lambda r: -r[0])
            for r in srt[:7]:
                print("%-58s %7.2f %7.2f %7.2f | %s %s" % (exit_name(r[5], r[6], r[7]), r[0], r[1], r[2], fmt(r[3]), fmt(r[4])))
            fam = (("stop only", [r for r in rows if r[5] is not None and r[6] is None and r[7] is None]),
                   ("trailing only", [r for r in rows if r[5] is None and r[6] is not None and r[7] is None]),
                   ("target only", [r for r in rows if r[5] is None and r[6] is None and r[7] is not None]))
            for nm, lst in fam:
                r = max(lst, key=lambda t: t[0])
                print("best %-13s %-44s %7.2f %7.2f %7.2f | %s %s" % (nm, exit_name(r[5], r[6], r[7]), r[0], r[1], r[2], fmt(r[3]), fmt(r[4])))


LEV_SETS = [(30, 0.30, 30), (30, 0.30, 60), (14, 0.30, 60)]
LEV_LEVELS = [1, 2, 3, 5]
LEV_MAXP = [5, 10, 20]
LEV_USE = [0.5, 1.0]     # share of equity used as margin when all slots are full
LEV_RULES = [("none", None, None, None), ("stop 30%", 0.3, None, None), ("stop 50%", 0.5, None, None),
             ("trailing 30% after 20% profit", None, (0.2, 0.3), None)]
LEV_FILLS = ["cons", "opt"]
LEV_SLIP = 0.001
LEV_MMR = 0.01           # maintenance margin: liquidation when the price rises 100%/leverage minus this


def simulate_lev(coins, entries, H, maxp, use, L, S, TR, T, fill, slip, fmode, funding):
    E0 = 100.0
    f = use / float(maxp)
    liqlevel = max(0.01, 1.0 / L - LEV_MMR)
    d_start = min(entries)
    d_end = max(c["d0"] + len(c["P"]) - 1 for c in coins)
    A, Y = TR if TR else (None, None)
    realized = 0.0
    open_pos = []
    curve = []
    rets = []
    liqs = 0
    util = 0.0
    for day in range(d_start, d_end + 1):
        still = []
        unreal = 0.0
        for pos in open_pos:
            c = coins[pos["ci"]]
            idx = day - c["d0"]
            p = c["P"][idx] if 0 <= idx < len(c["P"]) else None
            if p is None:
                p = pos["last"]
            pos["last"] = p
            if day > pos["eday"]:
                if fmode == "actual":
                    fr = pos["N"] * funding.get(c["base"], {}).get(day, 0.0)
                elif fmode == "assumed":
                    fr = pos["N"] * PORT_ASSUMED_FUNDING
                else:
                    fr = 0.0
                realized += fr
                pos["fund"] += fr
            r = p / pos["pe"]
            adv = r - 1.0
            liquidated = False
            ratio = None
            if S is not None and S < liqlevel and adv >= S:
                if fill == "opt":
                    ratio = 1.0 + S
                elif adv >= liqlevel:
                    liquidated = True
                else:
                    ratio = r
            elif TR is not None and (1.0 - pos["mn"]) >= A and r >= pos["mn"] * (1.0 + Y):
                lvl = pos["mn"] * (1.0 + Y)
                if fill == "opt" and lvl - 1.0 < liqlevel:
                    ratio = lvl
                elif adv >= liqlevel:
                    liquidated = True
                else:
                    ratio = r
            elif adv >= liqlevel:
                liquidated = True
            elif T is not None and r <= 1.0 - T:
                ratio = 1.0 - T
            elif day - pos["eday"] >= H:
                ratio = r
            if liquidated or ratio is not None:
                if liquidated:
                    pnl = -pos["Mg"]
                    liqs += 1
                else:
                    pnl = pos["N"] * (1.0 - ratio) - pos["N"] * ratio * (FEE + slip)
                realized += pnl
                rets.append((pnl - pos["cost"] + pos["fund"], pos["Mg"]))
            else:
                if r < pos["mn"]:
                    pos["mn"] = r
                still.append(pos)
                unreal += pos["N"] * (1.0 - r)
        open_pos = still
        equity = E0 + realized + unreal
        cand = entries.get(day)
        if cand and equity > 0:
            held = set(pos["ci"] for pos in open_pos)
            for chg, ci in sorted(cand, key=lambda t: t[0]):
                if len(open_pos) >= maxp:
                    break
                if ci in held:
                    continue
                c = coins[ci]
                p = c["P"][day - c["d0"]]
                Mg = equity * f
                N = Mg * L
                cost = N * (FEE + slip)
                realized -= cost
                open_pos.append({"ci": ci, "pe": p, "N": N, "Mg": Mg, "eday": day, "last": p, "mn": 1.0,
                                 "fund": 0.0, "cost": cost})
                held.add(ci)
        util += len(open_pos) * f
        eq_end = E0 + realized + unreal
        curve.append((day, eq_end))
        if eq_end <= 0:
            break
    return curve, rets, liqs, util / max(1, len(curve)), d_start, d_end


def leverage_mode(recs):
    fut = load_futures()
    if not fut:
        print("Needs futures_list.json (futures mode).")
        return
    funding = load_funding()
    sym_count = collections.Counter((r.get("sym") or "").upper() for r in recs)
    coins = []
    for rec in recs:
        sym = (rec.get("sym") or "").upper()
        if not sym or sym not in fut or sym_count[sym] > 1:
            continue
        P, removed = clean_price(rec["P"])
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        vals = [v for v in rec["T"] if v is not None]
        if not vals or (FUT_MIN_PEAK_TVL and max(vals) < FUT_MIN_PEAK_TVL):
            continue
        coins.append({"d0": rec["d0"], "P": P, "T": rec["T"], "base": sym, "min_i": max(0, fut[sym] - rec["d0"])})
    print("")
    print("LEVERAGE AND MARGIN STUDY (short A on coins with Binance USDT futures) | coins: %d" % len(coins))
    if not coins:
        return
    if funding:
        fm = "actual"
        print("Funding: real Binance funding rates for %d of %d coins (missing days count as 0)." %
              (sum(1 for c in coins if c["base"] in funding), len(coins)))
    else:
        fm = "assumed"
        print("Funding: funding.json not found; ASSUMING the short pays %.2f%% per day." % (-100 * PORT_ASSUMED_FUNDING))
    print("Isolated margin. Position margin = equity x (margin share / max positions); notional = margin x leverage.")
    print("Liquidation when the price rises by 100%%/leverage minus %.1f%% (maintenance margin); a liquidated position loses all its margin." % (100 * LEV_MMR))
    print("cons = stops exit at the first daily close beyond the level; opt = exactly at the level. Targets exit at their level.")
    print("Costs: fee %.2f%% + slippage %.2f%% per side on the notional. Daily closes only: intraday liquidations are NOT seen." % (100 * FEE, 100 * LEV_SLIP))
    rows = []
    for (N, thr, H) in LEV_SETS:
        entries = {}
        for ci, c in enumerate(coins):
            P = c["P"]
            T = c["T"]
            n = len(P)
            for i in range(max(N, c["min_i"]), n - 1):
                if T[i] is not None and T[i - N] is not None and P[i + 1] is not None:
                    chg = T[i] / T[i - N] - 1
                    if chg <= -thr:
                        entries.setdefault(c["d0"] + i + 1, []).append((chg, ci))
        if not entries:
            continue
        for L in LEV_LEVELS:
            for maxp in LEV_MAXP:
                for use in LEV_USE:
                    for rname, S, TR, T in LEV_RULES:
                        for fill in (LEV_FILLS if (S is not None or TR is not None) else ["cons"]):
                            curve, rets, liqs, util, d0_, d1_ = simulate_lev(coins, entries, H, maxp, use, L, S, TR, T, fill, LEV_SLIP, fm, funding)
                            tot, ann, dd = curve_stats(curve, d0_, d1_)
                            wins = [r for r in rets if r[0] > 0]
                            loss = [r for r in rets if r[0] <= 0]
                            nt = len(rets)
                            aw = 100.0 * sum(r[0] / r[1] for r in wins) / len(wins) if wins else 0.0
                            al = 100.0 * sum(r[0] / r[1] for r in loss) / len(loss) if loss else 0.0
                            gp = sum(r[0] for r in wins)
                            gl = -sum(r[0] for r in loss)
                            rows.append({"set": "N=%d thr=%d%% h=%d" % (N, int(round(thr * 100)), H), "L": L, "maxp": maxp,
                                         "use": use, "rule": rname, "fill": fill, "ret": tot, "ann": ann, "dd": dd,
                                         "trades": nt, "win": 100.0 * len(wins) / max(1, nt), "aw": aw, "al": al,
                                         "rr": (aw / abs(al)) if al else 0.0, "pf": (gp / gl) if gl > 0 else 0.0,
                                         "liq": 100.0 * liqs / max(1, nt), "util": 100.0 * util,
                                         "calmar": ann / max(1.0, dd)})
    first = "%-18s %2s %4s %4s %-30s %5s | %7s %7s %6s | %6s %5s %6s %6s %5s %5s %5s"
    head = first % ("setting", "L", "maxp", "use", "rule", "fill", "ret", "ann", "dd", "trades", "win%", "avgW", "avgL", "R/R", "PF", "liq%")

    def line(r):
        return first % (r["set"], r["L"], r["maxp"], "%.1f" % r["use"], r["rule"], r["fill"],
                        "%.1f" % r["ret"], "%.1f" % r["ann"], "%.1f" % r["dd"], r["trades"], "%.1f" % r["win"],
                        "%.1f" % r["aw"], "%.1f" % r["al"], "%.2f" % r["rr"], "%.2f" % r["pf"], "%.1f" % r["liq"])
    print("")
    print("ret = total return %, ann = yearly rate %, dd = worst drop %, avgW/avgL = average win / loss on the margin of a trade (%),")
    print("R/R = avgW / |avgL|, PF = profit factor (gross profit / gross loss), liq% = share of trades liquidated.")
    for fl in ("cons", "opt"):
        sub = [r for r in rows if r["fill"] == fl or r["rule"] == "none"]
        if fl == "opt":
            sub = [r for r in rows if r["fill"] == "opt"]
        print("")
        print("=== BEST ROW PER LEVERAGE (by ann/dd), fill = %s ===" % fl)
        print(head)
        for L in LEV_LEVELS:
            ss = [r for r in sub if r["L"] == L]
            if ss:
                print(line(max(ss, key=lambda r: r["calmar"])))
    cons = [r for r in rows if r["fill"] == "cons"]
    print("")
    print("=== TOP 15 BY ann/dd, fill = cons ===")
    print(head)
    for r in sorted(cons, key=lambda r: -r["calmar"])[:15]:
        print(line(r))
    print("")
    print("=== TOP 10 WITH WORST DROP <= 25%, fill = cons, by yearly rate ===")
    print(head)
    ok = [r for r in cons if r["dd"] <= 25.0]
    for r in sorted(ok, key=lambda r: -r["ann"])[:10]:
        print(line(r))
    if not ok:
        print("no configuration stayed within a 25% drop")
    path = os.path.join(OUT_DIR, "tvl_leverage.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["setting", "leverage", "max_positions", "margin_share", "rule", "fill", "ret", "ann", "maxdd",
                     "trades", "win_pct", "avg_win", "avg_loss", "reward_risk", "profit_factor", "liq_pct", "util_pct"])
        for r in rows:
            wr.writerow([r["set"], r["L"], r["maxp"], r["use"], r["rule"], r["fill"], "%.2f" % r["ret"], "%.2f" % r["ann"],
                         "%.2f" % r["dd"], r["trades"], "%.1f" % r["win"], "%.2f" % r["aw"], "%.2f" % r["al"],
                         "%.3f" % r["rr"], "%.3f" % r["pf"], "%.2f" % r["liq"], "%.1f" % r["util"]])
    print("")
    print("Saved: " + path)


def run_short_var(sig, P, H, min_i, stops):
    n = len(P)
    i = max(0, min_i)
    raw = []
    st = [[] for _ in stops]
    lim = n - 1 - H
    while i < lim:
        if sig[i]:
            pe = P[i + 1]
            px = P[i + 1 + H]
            if pe is not None and px is not None:
                r0 = (1 - FEE) - (px / pe) * (1 + FEE)
                raw.append(r0)
                for k, s in enumerate(stops):
                    r = r0
                    for d in range(1, H + 1):
                        pd = P[i + 1 + d]
                        if pd is not None and pd / pe - 1 >= s:
                            r = (1 - FEE) - min(pd / pe, 2.0) * (1 + FEE)
                            break
                    st[k].append(r)
                i += 1 + H
                continue
        i += 1
    return raw, st


def short_collect(recs, sel):
    res = {}
    base = {}
    base_st = {}
    for H in HOLDS:
        base[H] = [0, 0.0]
        base_st[H] = [[0, 0.0] for _ in STOPS]
    ncoins = 0

    def store(key, v):
        e = res.get(key)
        if e is None:
            e = {"raw": [], "st": [[] for _ in STOPS]}
            res[key] = e
        e["raw"].extend(v[0])
        for k in range(len(STOPS)):
            e["st"][k].extend(v[1][k])

    for rec in recs:
        if rec.get("skip"):
            continue
        min_i = sel(rec)
        if min_i is None:
            continue
        P, removed = clean_price(rec["P"])
        if sum(1 for v in P if v is not None) < MIN_COMMON_DAYS:
            continue
        T = rec["T"]
        n = len(P)
        ncoins += 1
        for H in HOLDS:
            for j in range(min_i, n - H):
                a = P[j]
                b = P[j + H]
                if a is not None and b is not None:
                    base[H][0] += 1
                    base[H][1] += (1 - FEE) - (b / a) * (1 + FEE)
                    for k, s_ in enumerate(STOPS):
                        r = (1 - FEE) - (b / a) * (1 + FEE)
                        for d in range(1, H + 1):
                            pd = P[j + d]
                            if pd is not None and pd / a - 1 >= s_:
                                r = (1 - FEE) - min(pd / a, 2.0) * (1 + FEE)
                                break
                        base_st[H][k][0] += 1
                        base_st[H][k][1] += r
        for N in A_LOOKBACKS:
            chg = [None] * n
            for i in range(N, n):
                if T[i] is not None and T[i - N] is not None:
                    chg[i] = T[i] / T[i - N] - 1
            for thr in A_THRESHOLDS:
                sig = [(c is not None and c <= -thr) for c in chg]
                for H in HOLDS:
                    store(("SA", N, thr, H), run_short_var(sig, P, H, min_i, STOPS))
        R = [None] * n
        for i in range(n):
            if P[i] is not None and T[i] is not None:
                R[i] = math.log(P[i] / T[i])
        for W in B_WINDOWS:
            Mb = roll_mean(R, W)
            for kf in B_FACTORS:
                up = -math.log(kf)
                sig = [(R[i] is not None and Mb[i] is not None and R[i] >= Mb[i] + up) for i in range(n)]
                for H in HOLDS:
                    store(("SB", W, kf, H), run_short_var(sig, P, H, min_i, STOPS))
    return res, base, base_st, ncoins


def short_extra(recs, fut):
    csv_rows = []
    groups_to_run = [("ALL COINS", lambda rec: 0)]
    if fut:
        sym_count = collections.Counter((r.get("sym") or "").upper() for r in recs)

        def peak_of(rec):
            vals = [v for v in rec["T"] if v is not None]
            return max(vals) if vals else 0.0

        def sel_fut(rec):
            sym = rec.get("sym")
            if not sym:
                return None
            sym = sym.upper()
            day = fut.get(sym)
            if day is None:
                return None
            if sym_count[sym] > 1:
                return None
            if FUT_MIN_PEAK_TVL and peak_of(rec) < FUT_MIN_PEAK_TVL:
                return None
            return max(0, day - rec["d0"])
        groups_to_run.append(("ONLY COINS WITH BINANCE USDT FUTURES (unique ticker, peak TVL >= %d, entries only after the futures listing month)" % FUT_MIN_PEAK_TVL, sel_fut))
        matched = [r for r in recs if r.get("sym") and fut.get(r["sym"].upper()) is not None]
        kept = [r for r in matched if sel_fut(r) is not None]
        print("")
        print("Futures match: %d coins matched by ticker, %d kept after removing ambiguous tickers and tiny-TVL coins." %
              (len(matched), len(kept)))
        print("Kept examples: %s" % ", ".join(sorted(set(r["sym"] for r in kept))[:30]))
    else:
        print("")
        print("No futures_list.json found: run the futures mode (GitHub) and put the file in the data folder.")
    for title, sel in groups_to_run:
        res, base, base_st, ncoins = short_collect(recs, sel)
        print("")
        print("SHORT ROBUSTNESS | " + title + " | coins: %d" % ncoins)
        if ncoins == 0:
            print("  no coins in this group (older data files have no symbols; use the new raw download).")
            continue
        bs = {}
        for H in HOLDS:
            bs[H] = 100.0 * base[H][1] / base[H][0] if base[H][0] else 0.0
        print("base short return: " + "  ".join("hold %d: %.2f" % (H, bs[H]) for H in HOLDS))
        for k, s_ in enumerate(STOPS):
            print("base with stop%d: " % int(round(s_ * 100)) + "  ".join(
                "hold %d: %.2f" % (H, 100.0 * base_st[H][k][1] / base_st[H][k][0] if base_st[H][k][0] else 0.0) for H in HOLDS))
        print("avg = plain mean; cap = every loss limited to -100% (1x margin liquidation); n<-100 = trades that lost more;")
        print("stop = exit when the daily close is that much above entry (stops are checked on daily closes only).")
        hdr = "%-20s %6s %7s %7s %7s %7s %6s" % ("setting", "n", "avg", "base", "edge", "cap", "n<-100")
        for s_ in STOPS:
            hdr += " %7s %7s" % ("stop%d" % int(round(s_ * 100)), "edge%d" % int(round(s_ * 100)))
        print(hdr)
        rows = []
        for key, e in res.items():
            n = len(e["raw"])
            if n == 0:
                continue
            avg = 100.0 * sum(e["raw"]) / n
            cap = 100.0 * sum(max(x, -1.0) for x in e["raw"]) / n
            below = sum(1 for x in e["raw"] if x < -1.0)
            sts = [100.0 * sum(x) / len(x) if x else 0.0 for x in e["st"]]
            rows.append((avg - bs[key[3]], key, n, avg, bs[key[3]], cap, below, sts))
        rows.sort(key=lambda t: -t[0])
        for edge, key, n, avg, b, cap, below, sts in rows[:30]:
            if key[0] == "SA":
                name = "SA N=%d thr=%d%% h=%d" % (key[1], int(round(key[2] * 100)), key[3])
            else:
                name = "SB W=%d k=%.2f h=%d" % (key[1], key[2], key[3])
            line = "%-20s %6d %7.2f %7.2f %7.2f %7.2f %6d" % (name, n, avg, b, edge, cap, below)
            for k, v in enumerate(sts):
                bst = 100.0 * base_st[key[3]][k][1] / base_st[key[3]][k][0] if base_st[key[3]][k][0] else 0.0
                line += " %7.2f %7.2f" % (v, v - bst)
            print(line)
        for edge, key, n, avg, b, cap, below, sts in rows:
            csv_rows.append([title[:12], key[0], key[1], key[2], key[3], n, "%.3f" % avg, "%.3f" % b,
                             "%.3f" % edge, "%.3f" % cap, below] + ["%.3f" % v for v in sts])
    path = os.path.join(OUT_DIR, "tvl_short_robust.csv")
    with open(path, "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["group", "signal", "p1", "p2", "hold", "n", "avg", "base", "edge", "avg_cap", "n_below_100"]
                    + ["stop%d" % int(round(s_ * 100)) for s_ in STOPS])
        for r in csv_rows:
            wr.writerow(r)
    print("")
    print("Saved: " + path)


# ======================= DAILY COLLECTOR =======================
COL_TFS = {"1m": 60, "3m": 180, "5m": 300, "15m": 900, "30m": 1800, "1h": 3600, "2h": 7200,
           "4h": 14400, "6h": 21600, "8h": 28800, "12h": 43200, "1d": 86400}
COL_BN_TFS = [x for x in os.environ.get("COLLECT_BN_TFS", "1d,4h,1h").split(",") if x in COL_TFS]
COL_MAX_MIN = float(os.environ.get("COLLECT_MAX_MINUTES", "300"))
COL_TRIES = 3                  # attempts for one request inside one run
COL_SLEEP = 2.0                # base pause between those attempts (seconds)
COL_ALT_AFTER_ATTEMPTS = 6     # gap attempts (all runs) before an alternative source may fill the gap
COL_ALT_AFTER_HOURS = 36       # or the gap age in hours
COL_GIVEUP_DAYS = 30           # a gap older than this is closed (alternative values stay, label A)
COL_CHECKPOINT = 100           # save after this many keys
COL_TAIL_DAYS = 3              # a series whose last value is older than this (in days) is treated as ended
COL_START = {"default": 1514764800, "bn": 1567296000}   # 2018-01-01 and 2019-09-01 (UTC)

COL_DS = {
    "tvl": {"dt": 86400, "snap": True, "lag": 7200, "alts": [], "ret": None, "start": "default"},
    "px_dl": {"dt": 86400, "snap": True, "lag": 7200, "alts": ["cmc"], "ret": None, "start": "default"},
    "cmc": {"dt": 86400, "snap": True, "lag": 7200, "alts": [], "ret": None, "start": "default"},
    "funding": {"dt": 86400, "snap": False, "lag": 0, "alts": [], "ret": None, "start": "bn", "monthly": True},
}
for _tf in COL_TFS:
    COL_DS["bn_fut_" + _tf] = {"dt": COL_TFS[_tf], "snap": False, "lag": 21600, "alts": ["bn_spot_" + _tf],
                               "ret": None, "start": "bn"}
    COL_DS["bn_spot_" + _tf] = {"dt": COL_TFS[_tf], "snap": False, "lag": 21600, "alts": [], "ret": None, "start": "bn"}


def col_now():
    return int(time.time())


def col_latest(cfg, now):
    dt = cfg["dt"]
    if cfg.get("monthly"):
        d = datetime.datetime.fromtimestamp(now, datetime.timezone.utc).date()
        ms = datetime.date(d.year, d.month, 1)
        return (ms.toordinal() - 719163) * 86400 - dt
    t = ((now - cfg["lag"]) // dt) * dt
    return t if cfg["snap"] else t - dt


def col_store_path(ds):
    return os.path.join(OUT_DIR, "store_%s.jsonl.gz" % ds)


def col_store_load(ds):
    recs = {}
    path = col_store_path(ds)
    if os.path.exists(path):
        with gzip.open(path, "rt") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    r = json.loads(line)
                except Exception:
                    continue
                recs[r["k"]] = r
    return recs


def col_store_save(ds, recs):
    path = col_store_path(ds)
    tmp = path + ".tmp"
    with gzip.open(tmp, "wt") as f:
        for r in recs.values():
            f.write(json.dumps(r, separators=(",", ":")) + "\n")
    os.replace(tmp, path)


def col_store(ds, stores):
    if ds not in stores:
        stores[ds] = col_store_load(ds)
    return stores[ds]


def col_save(stores, gaps):
    for ds in list(stores.get("_dirty", set())):
        col_store_save(ds, stores[ds])
    stores["_dirty"] = set()
    path = os.path.join(OUT_DIR, "gaps.json")
    gaps["closed"] = gaps["closed"][-500:]
    gaps["updated"] = col_now()
    with open(path + ".tmp", "w") as f:
        json.dump(gaps, f)
    os.replace(path + ".tmp", path)


def col_gaps_load():
    path = os.path.join(OUT_DIR, "gaps.json")
    if os.path.exists(path):
        try:
            with open(path) as f:
                g = json.load(f)
            g.setdefault("open", [])
            g.setdefault("closed", [])
            return g
        except Exception:
            pass
    return {"open": [], "closed": []}


def ser_new(key, dt):
    return {"k": key, "t0": None, "dt": dt, "v": [], "q": ""}


def ser_last(rec):
    if not rec or rec["t0"] is None:
        return None
    q = rec["q"]
    for i in range(len(q) - 1, -1, -1):
        if q[i] != "-":
            return rec["t0"] + i * rec["dt"]
    return None


def ser_get(rec, ts):
    if not rec or rec["t0"] is None:
        return None, "-"
    i = (ts - rec["t0"]) // rec["dt"]
    if i < 0 or i >= len(rec["v"]):
        return None, "-"
    return rec["v"][i], rec["q"][i]


def ser_set_many(rec, items):
    if not items:
        return
    dt = rec["dt"]
    tss = sorted(items)
    if rec["t0"] is None:
        rec["t0"] = tss[0]
    if tss[0] < rec["t0"]:
        shift = (rec["t0"] - tss[0]) // dt
        rec["v"] = [None] * shift + rec["v"]
        rec["q"] = "-" * shift + rec["q"]
        rec["t0"] = tss[0]
    last_idx = (tss[-1] - rec["t0"]) // dt
    if last_idx >= len(rec["v"]):
        n = last_idx + 1 - len(rec["v"])
        rec["v"].extend([None] * n)
        rec["q"] += "-" * n
    q = list(rec["q"])
    for ts, (v, c) in items.items():
        i = (ts - rec["t0"]) // dt
        rec["v"][i] = v
        q[i] = c
    rec["q"] = "".join(q)


def ranges_from_ts(tss, dt):
    out = []
    for ts in sorted(set(tss)):
        if out and ts - out[-1][1] == dt:
            out[-1][1] = ts
        else:
            out.append([ts, ts])
    return out


def ranges_points(ranges, dt):
    for a, b in ranges:
        for ts in range(a, b + 1, dt):
            yield ts


def col_gap_add(gaps, ds, key, missing, err, now):
    if not missing:
        return
    dt = COL_DS[ds]["dt"]
    for g in gaps["open"]:
        if g["ds"] == ds and g["key"] == key:
            g["ranges"] = ranges_from_ts(list(ranges_points(g["ranges"], dt)) + list(missing), dt)
            if err:
                g["last_error"] = err
            return
    ranges = ranges_from_ts(missing, dt)
    ret = COL_DS[ds].get("ret")
    gaps["open"].append({"ds": ds, "key": key, "ranges": ranges, "first_seen": now, "attempts": 0,
                         "last_try": None, "last_error": err or "",
                         "deadline": (ranges[0][0] + ret * 86400) if ret else None})


def col_try(fn):
    last = ""
    for k in range(COL_TRIES):
        try:
            return fn(), None
        except Exception as e:
            last = str(e)[:200]
            if COL_SLEEP:
                time.sleep(COL_SLEEP * (k + 1))
    return None, last


# ---- fetchers: each returns {timestamp: value} for the periods in [ts_from, ts_to] (empty dict if the source has none)
def fx_tvl(key, ts_from, ts_to, ctx):
    tv = {}
    for slug in ctx["groups"][key]["slugs"]:
        for day, v in protocol_tvl_days(slug).items():
            tv[day] = tv.get(day, 0.0) + v
        time.sleep(SLEEP)
    return dict((d * 86400, float(int(v))) for d, v in tv.items() if v > 0 and ts_from <= d * 86400 <= ts_to)


def fx_px_dl(key, ts_from, ts_to, ctx):
    pr = coin_price_days(key, ts_from // 86400)
    return dict((d * 86400, float("%.8g" % v)) for d, v in pr.items() if v > 0 and ts_from <= d * 86400 <= ts_to)


def fx_cmc(key, ts_from, ts_to, ctx):
    days = cmc_days(key, ts_from // 86400, ts_to // 86400)
    out = {}
    for d, (cl, mc) in days.items():
        ts = d * 86400
        if ts_from <= ts <= ts_to and (cl or mc):
            out[ts] = [float("%.8g" % cl) if cl else None, float("%.8g" % mc) if mc else None]
    return out


def bn_parse_klines(data, ts_from, ts_to):
    out = {}
    zf = zipfile.ZipFile(io.BytesIO(data))
    for nm in zf.namelist():
        for line in zf.read(nm).decode("utf-8", "replace").splitlines():
            p = line.strip().split(",")
            if len(p) < 6 or not p[0].isdigit():
                continue
            t = int(p[0])
            t = t // 1000000 if t > 10 ** 14 else t // 1000
            if ts_from <= t <= ts_to:
                out[t] = [float("%.8g" % float(p[1])), float("%.8g" % float(p[2])), float("%.8g" % float(p[3])),
                          float("%.8g" % float(p[4])), float("%.8g" % float(p[5]))]
    return out


def bn_months(d0, d1):
    cur = datetime.date(d0.year, d0.month, 1)
    while cur <= d1:
        nxt = datetime.date(cur.year + (cur.month // 12), cur.month % 12 + 1, 1)
        yield cur, nxt - datetime.timedelta(days=1)
        cur = nxt


def fx_bn(market, tf, sym, ts_from, ts_to):
    utc = datetime.timezone.utc
    d0 = datetime.datetime.fromtimestamp(ts_from, utc).date()
    d1 = datetime.datetime.fromtimestamp(ts_to, utc).date()
    today = datetime.datetime.fromtimestamp(col_now(), utc).date()
    this_month = datetime.date(today.year, today.month, 1)
    prev_month = datetime.date(this_month.year - (1 if this_month.month == 1 else 0),
                               12 if this_month.month == 1 else this_month.month - 1, 1)
    out = {}
    base = "%s/data/%s" % (S3_BASE, market)
    for ms, me in bn_months(d0, d1):
        used_monthly = False
        if ms >= d0 and me <= d1 and ms < this_month:
            url = "%s/monthly/klines/%s/%s/%s-%s-%04d-%02d.zip" % (base, sym, tf, sym, tf, ms.year, ms.month)
            data = get_bytes(url)
            if data is not None:
                out.update(bn_parse_klines(data, ts_from, ts_to))
                used_monthly = True
            elif ms < prev_month:
                continue
        if used_monthly:
            continue
        day = max(ms, d0)
        last = min(me, d1)
        while day <= last:
            url = "%s/daily/klines/%s/%s/%s-%s-%s.zip" % (base, sym, tf, sym, tf, day.isoformat())
            data = get_bytes(url)
            if data is not None:
                out.update(bn_parse_klines(data, ts_from, ts_to))
            day += datetime.timedelta(days=1)
    return out


def fx_funding(sym, ts_from, ts_to, ctx):
    utc = datetime.timezone.utc
    d0 = datetime.datetime.fromtimestamp(ts_from, utc).date()
    d1 = datetime.datetime.fromtimestamp(ts_to, utc).date()
    out = {}
    for ms, me in bn_months(d0, d1):
        url = "%s/data/futures/um/monthly/fundingRate/%s/%s-fundingRate-%04d-%02d.zip" % (S3_BASE, sym, sym, ms.year, ms.month)
        data = get_bytes(url)
        if data is None:
            continue
        zf = zipfile.ZipFile(io.BytesIO(data))
        for nm in zf.namelist():
            for line in zf.read(nm).decode("utf-8", "replace").splitlines():
                parts = line.strip().split(",")
                if len(parts) < 3 or not parts[0].isdigit():
                    continue
                ts = (int(parts[0]) // 86400000) * 86400
                if ts_from <= ts <= ts_to:
                    out[ts] = out.get(ts, 0.0) + float(parts[-1])
    return out


COL_FETCH = {"tvl": fx_tvl, "px_dl": fx_px_dl, "cmc": fx_cmc, "funding": fx_funding}
for _tf in COL_TFS:
    COL_FETCH["bn_fut_" + _tf] = (lambda t: (lambda key, a, b, ctx: fx_bn("futures/um", t, key, a, b)))(_tf)
    COL_FETCH["bn_spot_" + _tf] = (lambda t: (lambda key, a, b, ctx: fx_bn("spot", t, key, a, b)))(_tf)


def col_bn_symbols(ctx):
    if "bn_syms" in ctx:
        return ctx["bn_syms"]
    fut = load_futures()
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    bases = eligible_bases(load_cache(raw_path), fut) if (fut and os.path.exists(raw_path)) else None
    prefs, keys0 = s3_list("data/futures/um/monthly/klines/", "/")
    syms = [p.rstrip("/").split("/")[-1] for p in prefs]
    syms = [x for x in syms if re.match(r"^[A-Z0-9]+USDT$", x)]
    pick = []
    for sy in syms:
        b = sy[:-4]
        names = [b]
        m2 = re.match(r"^(?:1000000|100000|10000|1000|1M)(.+)$", b)
        if m2:
            names.append(m2.group(1))
        if bases is None or any(n in bases for n in names):
            pick.append(sy)
    ctx["bn_syms"] = pick
    return pick


def col_keys(ds, ctx):
    if ctx.get("keys") and ds in ctx["keys"]:
        return ctx["keys"][ds]
    if ds in ("tvl", "px_dl"):
        return ctx["ids"]
    if ds == "cmc":
        return sorted(set(g["cmc"] for g in ctx["groups"].values() if g.get("cmc")))
    return col_bn_symbols(ctx)


def col_ctx():
    ids, groups = load_groups()
    return {"ids": ids, "groups": groups}


def col_enabled():
    env = os.environ.get("COLLECT_DATASETS")
    if env:
        return [x for x in env.split(",") if x in COL_DS]
    out = ["cmc", "px_dl", "tvl"]
    out += ["bn_spot_" + t for t in COL_BN_TFS]
    out += ["bn_fut_" + t for t in COL_BN_TFS]
    out.append("funding")
    return out


def col_alt_value(ds, key, ts, ctx, stores):
    # an alternative value is taken only from a PRIMARY (label P) point of the alternative dataset
    for alt in COL_DS[ds]["alts"]:
        if ds == "px_dl" and alt == "cmc":
            cid = (ctx["groups"].get(key) or {}).get("cmc")
            if not cid:
                continue
            v, q = ser_get(col_store(alt, stores).get(cid), ts)
            if q == "P" and v and v[0]:
                return v[0]
        elif alt.startswith("bn_spot_"):
            v, q = ser_get(col_store(alt, stores).get(key), ts)
            if q == "P" and v is not None:
                return v
    return None


def col_collect_ds(ds, ctx, stores, gaps, deadline, log):
    cfg = COL_DS[ds]
    dt = cfg["dt"]
    recs = col_store(ds, stores)
    now = col_now()
    latest = col_latest(cfg, now)
    fetch = COL_FETCH[ds]
    keys = col_keys(ds, ctx)
    start = ctx.get("start") or COL_START[cfg["start"]]
    tail_periods = max(COL_TAIL_DAYS, COL_TAIL_DAYS * 86400 // dt)
    new_pts = 0
    n = 0
    for key in keys:
        if time.time() > deadline:
            log("[%s] time budget reached after %d keys" % (ds, n))
            break
        n += 1
        rec = recs.get(key)
        last = ser_last(rec)
        if rec and rec.get("ended") and now - rec.get("chk", 0) < 7 * 86400:
            continue
        ts_from = ((last + dt) if last is not None else start) // dt * dt
        if ts_from > latest:
            continue
        got, err = col_try(lambda: fetch(key, ts_from, latest, ctx))
        if err is not None:
            span = (latest - ts_from) // dt + 1
            if span <= 2000 or last is not None:
                col_gap_add(gaps, ds, key, list(range(ts_from, latest + 1, dt)), err, now)
            else:
                col_gap_add(gaps, ds, key, list(range(latest - 1999 * dt, latest + 1, dt)), err, now)
            continue
        if rec is None and got:
            rec = ser_new(key, dt)
            recs[key] = rec
        if not got:
            if rec is not None and last is not None:
                if (latest - last) // dt <= tail_periods:
                    col_gap_add(gaps, ds, key, list(range(last + dt, latest + 1, dt)), "source returned nothing new", now)
                else:
                    rec["ended"] = True
                    rec["chk"] = now
                    stores.setdefault("_dirty", set()).add(ds)
            elif rec is None:
                recs[key] = {"k": key, "t0": None, "dt": dt, "v": [], "q": "", "ended": True, "chk": now}
                stores.setdefault("_dirty", set()).add(ds)
            else:
                rec["chk"] = now
                stores.setdefault("_dirty", set()).add(ds)
            continue
        tss = sorted(got)
        ser_set_many(rec, dict((ts, (got[ts], "P")) for ts in tss))
        new_pts += len(tss)
        stores.setdefault("_dirty", set()).add(ds)
        grid_start = ts_from if last is not None else tss[0]
        missing = [ts for ts in range(grid_start, tss[-1] + 1, dt) if ts not in got]
        if (latest - tss[-1]) // dt <= tail_periods:
            missing += list(range(tss[-1] + dt, latest + 1, dt))
            rec.pop("ended", None)
        else:
            rec["ended"] = True
            rec["chk"] = now
        # points of the grid that are already stored with a value are not gaps
        missing = [ts for ts in missing if ser_get(rec, ts)[1] == "-"]
        col_gap_add(gaps, ds, key, missing, "", now)
        if n % COL_CHECKPOINT == 0:
            col_save(stores, gaps)
    log("[%s] keys %d, new points %d" % (ds, n, new_pts))


def col_process_gaps(ctx, stores, gaps, deadline, log):
    now = col_now()
    filled = 0
    alt_filled = 0
    closed = 0
    items = sorted(gaps["open"], key=lambda g: (g.get("deadline") or 10 ** 12, g["first_seen"]))
    for g in items:
        if time.time() > deadline:
            log("[gaps] time budget reached")
            break
        ds = g["ds"]
        cfg = COL_DS[ds]
        dt = cfg["dt"]
        key = g["key"]
        recs = col_store(ds, stores)
        rec = recs.get(key)
        if rec is None:
            rec = ser_new(key, dt)
            recs[key] = rec
        a = min(r[0] for r in g["ranges"])
        b = max(r[1] for r in g["ranges"])
        g["attempts"] += 1
        g["last_try"] = now
        got, err = col_try(lambda: COL_FETCH[ds](key, a, b, ctx))
        if err is not None:
            g["last_error"] = err
            got = {}
        else:
            g["last_error"] = ""
        want = set(ranges_points(g["ranges"], dt))
        items_p = dict((ts, (got[ts], "P")) for ts in got if ts in want)
        if items_p:
            ser_set_many(rec, items_p)
            filled += len(items_p)
            stores.setdefault("_dirty", set()).add(ds)
        remaining = sorted(ts for ts in want if ts not in items_p)
        age_h = (now - g["first_seen"]) / 3600.0
        if remaining and (g["attempts"] >= COL_ALT_AFTER_ATTEMPTS or age_h >= COL_ALT_AFTER_HOURS) and cfg["alts"]:
            alt_items = {}
            for ts in remaining:
                if ser_get(rec, ts)[1] == "A":
                    continue
                v = col_alt_value(ds, key, ts, ctx, stores)
                if v is not None:
                    alt_items[ts] = (v, "A")
            if alt_items:
                ser_set_many(rec, alt_items)
                alt_filled += len(alt_items)
                stores.setdefault("_dirty", set()).add(ds)
        if not remaining:
            gaps["open"].remove(g)
            gaps["closed"].append({"ds": ds, "key": key, "first_seen": g["first_seen"], "closed": now,
                                   "attempts": g["attempts"], "how": "primary"})
            closed += 1
            continue
        g["ranges"] = ranges_from_ts(remaining, dt)
        if age_h >= COL_GIVEUP_DAYS * 24:
            still = [ts for ts in remaining if ser_get(rec, ts)[1] == "-"]
            gaps["open"].remove(g)
            gaps["closed"].append({"ds": ds, "key": key, "first_seen": g["first_seen"], "closed": now,
                                   "attempts": g["attempts"], "how": "gave up (%d points still empty, rest alternative)" % len(still)})
            closed += 1
    log("[gaps] open %d, filled by primary %d points, filled by alternative %d points, closed %d" %
        (len(gaps["open"]), filled, alt_filled, closed))


def col_run(mode, ctx=None, log=None):
    t0 = time.time()
    deadline = t0 + COL_MAX_MIN * 60
    lines = []

    def lg(msg):
        lines.append(msg)
        print(msg, flush=True)
    stores = {"_dirty": set()}
    gaps = col_gaps_load()
    if ctx is None:
        ctx = col_ctx()
    if mode == "collect":
        for ds in col_enabled():
            col_collect_ds(ds, ctx, stores, gaps, deadline, lg)
            col_save(stores, gaps)
        col_process_gaps(ctx, stores, gaps, deadline, lg)
    else:
        col_process_gaps(ctx, stores, gaps, deadline, lg)
    col_save(stores, gaps)
    lg("done in %.0f seconds" % (time.time() - t0))
    return lines


def col_status():
    gaps = col_gaps_load()
    print("")
    print("COLLECTOR STATUS | open gaps: %d | closed (kept): %d" % (len(gaps["open"]), len(gaps["closed"])))
    for ds in sorted(COL_DS):
        path = col_store_path(ds)
        if not os.path.exists(path):
            continue
        recs = col_store_load(ds)
        npts = 0
        nalt = 0
        last = 0
        for r in recs.values():
            npts += sum(1 for c in r["q"] if c != "-")
            nalt += r["q"].count("A")
            lt = ser_last(r)
            if lt and lt > last:
                last = lt
        print("%-14s keys %5d | points %9d | alternative-labelled %6d | newest %s" %
              (ds, len(recs), npts, nalt, datetime.datetime.fromtimestamp(last, datetime.timezone.utc).strftime("%Y-%m-%d %H:%M") if last else "-"))
    by = collections.Counter(g["ds"] for g in gaps["open"])
    if by:
        print("open gaps by dataset: " + ", ".join("%s:%d" % (k, v) for k, v in by.most_common()))
        oldest = min(gaps["open"], key=lambda g: g["first_seen"])
        print("oldest open gap: %s %s since %s, attempts %d, last error: %s" %
              (oldest["ds"], oldest["key"], datetime.datetime.fromtimestamp(oldest["first_seen"], datetime.timezone.utc).strftime("%Y-%m-%d %H:%M"),
               oldest["attempts"], oldest.get("last_error") or "-"))


def main():
    cache_path = os.path.join(OUT_DIR, "tvl_cache.jsonl")
    mcap_path = os.path.join(OUT_DIR, "tvl_mcap.jsonl")
    raw_path = os.path.join(OUT_DIR, "tvl_raw.jsonl")
    cmc_path = os.path.join(OUT_DIR, "tvl_cmc.jsonl")
    mode = sys.argv[1] if len(sys.argv) > 1 else "backtest"
    if mode == "cmctest":
        cmc_test(sys.argv[2] if len(sys.argv) > 2 else "20250513")
        return
    if mode == "futures":
        futures_build(os.path.join(OUT_DIR, FUT_FILE_NAME))
        return
    if mode in ("collect", "gaps"):
        col_run(mode)
        return
    if mode == "collect-status":
        col_status()
        return
    if mode == "coverage":
        coverage_mode()
        return
    if mode == "funding":
        funding_build(os.path.join(OUT_DIR, "funding.json"))
        return
    if mode == "probe":
        probe_mode()
        return
    if mode == "futures-check":
        futures_check()
        return
    if mode == "download":
        ids, groups = load_groups()
        print("Coins to process: %d" % len(ids))
        download_raw(ids, groups, raw_path)
        print("Download step finished. File: " + raw_path)
        return
    if mode == "cmc":
        if not os.path.exists(raw_path):
            print("Run the download mode first: " + raw_path + " not found.")
            return
        ids, groups = load_groups()
        have = sum(1 for g in ids if groups[g].get("cmc"))
        print("Coins with a CoinMarketCap id: %d of %d" % (have, len(ids)))
        if have == 0:
            print("The DefiLlama list gave no cmcId field, so coins cannot be matched. Stopping.")
            return
        cmc_all(ids, groups, load_cache(raw_path), cmc_path)
        print("CoinMarketCap step finished. File: " + cmc_path)
        return
    if mode == "download-legacy":
        ids, groups = load_groups()
        print("Coins to process: %d" % len(ids))
        download_all(ids, groups, cache_path)
        print("Download step finished. File: " + cache_path)
        return
    if mode == "mcap":
        if not os.path.exists(cache_path):
            print("Run the download-legacy mode first: " + cache_path + " not found.")
            return
        ids, groups = load_groups()
        have = sum(1 for g in ids if groups[g].get("cmc"))
        print("Coins with a CoinMarketCap id: %d of %d" % (have, len(ids)))
        if have == 0:
            print("The DefiLlama list gave no cmcId field, so coins cannot be matched. Stopping.")
            return
        mcap_all(ids, groups, load_cache(cache_path), mcap_path)
        print("Market cap step finished. File: " + mcap_path)
        return
    recs, mcaps = load_data()
    if recs is None:
        return
    if mode == "stability":
        stability_report(recs, mcaps)
        return
    if mode == "portfolio":
        portfolio_mode(recs)
        return
    if mode == "horizon":
        horizon_mode(recs, mcaps)
        return
    if mode == "stoploss":
        stoploss_mode(recs)
        return
    if mode == "exits":
        exits_mode(recs)
        return
    if mode == "leverage":
        leverage_mode(recs)
        return
    if mode == "control":
        control_mode(recs)
        return
    if mode == "short":
        short_mode(recs, mcaps)
        short_extra(recs, load_futures())
        return
    res, base_all, base_c, info = backtest(recs, mcaps)
    report(res, base_all, base_c, info)
    stability_report(recs, mcaps)


if __name__ == "__main__":
    main()
