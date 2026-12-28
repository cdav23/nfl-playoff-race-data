#!/usr/bin/env python3
"""NFL Playoff Race feed.

Playoff odds come from the nfl-predictor season sims and clinch/elimination
scenarios from nfl-playoff-web's exact engine. The result is written to
../feed/feed.json.

Each run first checks ESPN's scoreboard and does the full build only when a
game is live, a game changed state since the last run, or the day's first
build after 6 AM Eastern hasn't happened yet (use --force to always build).
The week's scenarios and each game's pre-kickoff odds are kept in state/
between runs, because every run starts fresh.
"""

import hashlib
import importlib.util
import json
import sys
import time
import urllib.request
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATE = HERE / "state"
FEED = HERE.parent / "feed" / "feed.json"
FEED_VERSION = 1
MORNING_HOUR = 6
SCOREBOARD = "https://site.api.espn.com/apis/site/v2/sports/football/nfl/scoreboard"

sys.path.insert(0, str(HERE))
from ways import segments  # noqa: E402


def read_json(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def write_json(path, data, **kw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, **kw), encoding="utf-8")


def fetch(url):
    req = urllib.request.Request(url, headers={"User-Agent": "nfl-playoff-race-feed"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode("utf-8"))


# ---------- should this run build? ----------

def input_key():
    """Fingerprint of the ratings inputs that change between games (FPI, Sagarin,
    spreads for this week and every week left), the same ones the web app rebuilds on. None if a source
    is down, so an outage never forces a build without it."""
    try:
        NP = load("np_gate", "nfl-predictor", "server.py")
        D, NE = NP.D, NP.NE
        season, _stype, week = NE.fetch_current_week()
        teams = D.fetch_teams()
        sag, sag_home, _ = D.fetch_sagarin(teams)
        data = {"fpi": D.fetch_fpi(season), "sagarin": sag, "sag_home": sag_home,
                "spreads": sorted((str(g["id"]), g.get("spread"))
                                  for w in range(week, NE.SEASON_WEEKS + 1) for g in D.fetch_week(season, w))}
    except Exception as e:
        print("input check skipped:", e)
        return None
    return hashlib.sha1(json.dumps(data, sort_keys=True, default=str).encode()).hexdigest()


def gate(force):
    """(build?, reason, gate state to save)."""
    sb = fetch(SCOREBOARD)
    stype = (sb.get("season") or {}).get("type")
    states = {}
    for ev in sb.get("events", []):
        st = ((ev.get("competitions") or [{}])[0].get("status") or {}).get("type") or {}
        states[str(ev["id"])] = st.get("state", "pre")
    saved = read_json(STATE / "gate.json", {})
    today = time.strftime("%Y-%m-%d")
    new = {"states": states, "last_full": saved.get("last_full", "")}
    if force:
        return True, "forced", new
    if stype != 2:
        return False, f"not regular season (season type {stype})", new
    key = input_key()
    new["inputs"] = key or saved.get("inputs")
    if any(s == "in" for s in states.values()):
        return True, "game live", new
    old = saved.get("states", {})
    changed = [gid for gid, s in states.items() if old.get(gid) not in (None, s)]
    if changed:
        return True, f"{len(changed)} game(s) changed state", new
    if saved.get("last_full") != today and time.localtime().tm_hour >= MORNING_HOUR:
        return True, "morning build", new
    if key and saved.get("inputs") and key != saved["inputs"]:
        return True, "ratings or spreads changed", new
    return False, "nothing new", new


# ---------- model modules ----------

def load(name, folder, mod):
    path = str(HERE / folder)
    sys.path.insert(0, path)
    spec = importlib.util.spec_from_file_location(name, path + "/" + mod)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    sys.path.pop(0)
    for k in ("server", "nfl_engine", "nfl_data", "nfl_sim"):
        sys.modules.pop(k, None)
    return m


def unpack_mask(v):
    """Success masks are saved as hex (big ones pass Python's int-to-text digit limit)."""
    return int(v, 16) if isinstance(v, str) else v


def load_scenarios(PW):
    s = read_json(STATE / "scenarios.json", None)
    if not s:
        return
    per_team = {}
    for x, targets in s["per_team"].items():
        per_team[x] = {}
        for target, sc in targets.items():
            per_team[x][target] = {"games": sc["games"], "success": unpack_mask(sc["success"]),
                                   "cases": [{int(i): frozenset(c) for i, c in case.items()} for case in sc["cases"]]}
    items = []
    for x in s["order"]:
        items.extend(PW.merge_targets(x, per_team.get(x, {})))
    PW._scenario_memory.update(key=tuple(s["key"]), order=s["order"], per_team=per_team,
                               pending={tuple(p) for p in s["pending"]}, items=items)


def save_scenarios(PW):
    m = PW._scenario_memory
    if m["key"] is None:
        return
    per_team = {x: {t: {"games": sc["games"], "success": format(sc["success"], "x"),
                        "cases": [{str(i): sorted(c) for i, c in case.items()} for case in sc["cases"]]}
                    for t, sc in targets.items()} for x, targets in m["per_team"].items()}
    write_json(STATE / "scenarios.json", {"key": list(m["key"]), "order": m["order"], "per_team": per_team,
                                          "pending": sorted(list(p) for p in m["pending"])})


# ---------- the build ----------

def phrase(team, gkey, res):
    a, h = gkey.split("@")
    win = h if res == "H" else a
    if team in (a, h):
        return "WIN" if win == team else "LOSS"
    return win + " WIN"


def build():
    PW = load("pw_server", "nfl-playoff-web", "server.py")
    NP = load("np_server", "nfl-predictor", "server.py")
    D, NE = NP.D, NP.NE

    load_scenarios(PW)
    pw = PW.compute()
    save_scenarios(PW)

    src = {"teams": D.fetch_teams()}
    season, stype, week = NE.fetch_current_week()
    src["weeks"] = {w: D.fetch_week(season, w) for w in range(1, NE.SEASON_WEEKS + 1)}
    try:
        src["fpi"] = D.fetch_fpi(season)
    except Exception as e:
        print("FPI unavailable:", e)
        src["fpi"] = {}
    try:
        src["sagarin"], src["sag_home"], src["sag_date"] = D.fetch_sagarin(src["teams"])
    except Exception as e:
        print("Sagarin unavailable:", e)
        src["sagarin"], src["sag_home"], src["sag_date"] = {}, None, ""
    src.update(season=season, week=week, games=[g for w in sorted(src["weeks"]) for g in src["weeks"][w]])

    pre = read_json(STATE / "pregame.json", {})
    NP._pregame["make"] = pre.get("make")
    NP._pregame["pending"] = set(pre.get("pending", []))
    v = NP.build_view(src)
    write_json(STATE / "pregame.json", {"make": NP._pregame["make"], "pending": sorted(NP._pregame["pending"])})

    sim, teams = v["sim"], v["teams"]
    ab = {t: teams[t]["abbr"] for t in teams}
    out = {"v": FEED_VERSION, "updated": datetime.now().astimezone().isoformat(timespec="minutes"),
           "week": week, "season": season, "n": sim["n"], "teams": {}, "games": [], "clinch": []}
    for t, info in teams.items():
        w, l, ti = v["rec"][t]
        out["teams"][ab[t]] = {
            "conf": info["conf"], "div": info["div"], "nick": info["nick"].upper(),
            "rec": f"{w}-{l}" + (f"-{ti}" if ti else ""),
            "mk": round(sim["make"][t], 2), "dv": round(sim["div"][t], 2), "one": round(sim["top"][t], 2),
            "seeds": {k: round(p, 2) for k, p in sim["seeds"][t].items()},
            "pos": v["pos"].get(t), "cr": v["conf_rank"].get(t), "marks": pw["rows"][t]["marks"]}

    # division still winnable: proven from win totals, and no division seed left in the
    # dashboard's seed range (which carries the tiebreak-aware division check and the exact table)
    E = PW.E
    st = E.build_state(PW.store.teams, PW.store.games())
    for t in teams:
        out_div = not E.can_win_division(st, t)
        if not any(sd <= E.DIVISION_SEEDS for sd in pw["rows"][t]["seeds"]):
            out_div = True
        out["teams"][ab[t]]["div_alive"] = not out_div

    # this week's games: odds, swing and each team's odds if it wins or loses
    for s in v["swings"]:
        g = s["game"]
        out["games"].append({
            "id": g["id"], "home": ab[g["home"]], "away": ab[g["away"]], "date": g["date"],
            "p_home": round(s["p_home"], 2), "lev": round(s["leverage"], 2), "rare": s["rare"],
            "moves": [{"t": ab[x[0]], "now": round(x[2], 2), "if_h": round(x[3], 2), "if_a": round(x[4], 2), "solid": x[5]}
                      for x in s["deltas"][:6]]})
        sw = sim["swing"].get(g["id"]) or {}
        for side, other, home in ((g["home"], g["away"], True), (g["away"], g["home"], False)):
            ih = sw.get("if_home", {}).get(side)
            ia = sw.get("if_away", {}).get(side)
            if ih is None or ia is None:
                ih = ia = None
            out["teams"][ab[side]]["nx"] = {
                "opp": ab[other], "home": home, "date": g["date"],
                "pw": round(s["p_home"] if home else 100 - s["p_home"], 2),
                "if_w": None if ih is None else round(ih if home else ia, 2),
                "if_l": None if ih is None else round(ia if home else ih, 2)}
    for t in teams:
        if "nx" not in out["teams"][ab[t]]:
            up = sorted((g for g in v["games"] if g["outcome"] is None and t in (g["home"], g["away"])), key=lambda g: g["date"])
            if up:
                g = up[0]
                home = g["home"] == t
                out["teams"][ab[t]]["nx"] = {"opp": ab[g["away"] if home else g["home"]], "home": home, "date": g["date"],
                                             "pw": None, "if_w": None, "if_l": None}

    # odds at the kickoff of each team's latest finished game, for UP/DOWN
    kick = NP.load_json(NP.KICKOFF_FILE, {})
    before = {}
    for g in sorted((g for g in v["games"] if g["outcome"] is not None and g["id"] in kick), key=lambda g: g["date"]):
        for t in (g["home"], g["away"]):
            if t in kick[g["id"]]["make"]:
                before[t] = kick[g["id"]]["make"][t]
    for t in teams:
        out["teams"][ab[t]]["pm"] = round(before[t], 2) if t in before else None

    # the week's scenarios, held all week and checked off as games finish
    by_id = {g["id"]: g for g in pw["games"]}
    finals = {}
    for g in pw["games"]:
        if g["outcome"] is not None and g["week"] == pw["week"]:
            finals[f"{ab[g['away']]}@{ab[g['home']]}"] = g["outcome"]

    def part_state(team, part):
        who = team if part in ("WIN", "LOSS") else part[:-4]
        k = next((k for k in finals if who in k.split("@")), None)
        if k is None:
            return ""
        a, h = k.split("@")
        res = finals[k]
        winner = h if res == "H" else a if res == "A" else None
        if part in ("WIN", "LOSS"):
            return "met" if (winner == team) == (part == "WIN") else "fail"
        return "met" if winner == who else "fail"

    for s in pw["scenarios"]:
        x = ab[s["team"]]
        cases = [{f"{ab[by_id[s['games'][i]]['away']]}@{ab[by_id[s['games'][i]]['home']]}": sorted(c)
                  for i, c in case.items()} for case in s["cases"]]
        ways = []
        for case in cases:
            parts = sorted((phrase(x, k, ([r for r in res if r != "T"] or res)[0]) for k, res in case.items()),
                           key=lambda p: (p not in ("WIN", "LOSS"), p))
            txt = " + ".join(parts)
            if txt and txt not in ways:
                ways.append(txt)
        done = any(all(by_id[s["games"][i]]["outcome"] in c for i, c in case.items()) for case in s["cases"])
        segs, n_ways = segments(ways) if ways else ([], 0)
        out["clinch"].append({
            "team": x, "target": s["target"], "label": s["label"],
            "chance": 100.0 if done else round(100 * s["chance"], 2),
            "status": "done" if done else ("failed" if s["chance"] <= 1e-9 else "live"),
            "ways": ways, "short": "".join(t for t, _ in segs), "n_ways": n_ways,
            "segs": [[t, part_state(x, p) if p else ""] for t, p in segs]})

    write_json(FEED, out, separators=(",", ":"))
    print(f"feed: week {week}, {len(out['clinch'])} scenarios, {FEED.stat().st_size // 1024} KB")


def main():
    force = "--force" in sys.argv
    ok, why, g = gate(force)
    print("gate:", why)
    if not ok:
        write_json(STATE / "gate.json", g, indent=1)
        print("BUILD=0")
        return
    t0, started = time.time(), time.localtime()
    build()
    # only a build started after the morning hour counts as the morning build
    if started.tm_hour >= MORNING_HOUR:
        g["last_full"] = time.strftime("%Y-%m-%d", started)
    write_json(STATE / "gate.json", g, indent=1)
    print(f"built in {time.time() - t0:.0f} s")
    print("BUILD=1")


if __name__ == "__main__":
    import softfail
    softfail.run(main, keep=[STATE, HERE / "nfl-predictor" / "data"], marker=STATE / "source_down.json")
