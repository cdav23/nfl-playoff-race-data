#!/usr/bin/env python3
"""NFL '26 Predictor: simulates the rest of the season and the playoffs
from ESPN scores and lines, ESPN FPI and Sagarin's ratings, with the real
NFL tiebreakers (nfl-playoff-web's engine). Pages: division standings,
power ratings, the projected bracket, playoff odds, this week's games.

Run: python server.py  (serves http://127.0.0.1:8942/)
Stdlib only."""

import json
import math
import threading
import time
import traceback
import webbrowser
from datetime import datetime
from html import escape
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

import nfl_data as D
import nfl_sim as S

NE = D.NE
PORT = 8942
LIVE_POLL = 60            # current week's scores
FULL_POLL = 30 * 60       # whole schedule and FPI
SAGARIN_POLL = 30 * 60    # Sagarin feeds the ratings: as often as the feed rebuilds
SIMS = 10000
PAGE_REFRESH = 60
# Below a 5% upset chance the "if the underdog wins" seasons are too few
# for steady numbers.
RARE_UPSET = 0.05
MIN_SWING = 0.5       # smaller rounds to 0 on the page
# A division title counts half as much as a playoff berth in a game's
# importance, so division games (which move division races most) rank higher.
DIV_WEIGHT = 0.5

ROOT = Path(__file__).resolve().parent
# Each game's playoff odds as of kickoff, so live and final games can show
# how far teams moved.
KICKOFF_FILE = ROOT / "data" / "kickoff.json"

# ---------- state ----------

class State:
    def __init__(self):
        self.lock = threading.Lock()
        self.view = None
        self.updated = None
        self.checked = None
        self.error = None

    def store(self, view=None, error=None):
        with self.lock:
            if view is not None:
                self.view = view
                self.updated = datetime.now()
            self.checked = datetime.now()
            self.error = error

    def snapshot(self):
        with self.lock:
            return self.view, self.updated, self.error, self.checked


state = State()


def load_json(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default

# ---------- the model run ----------

_pregame = {"make": None, "pending": set()}


def record_kickoffs(games, make):
    """Save the last pre-game odds for each game that has just started.
    A game already under way when the predictor starts has no pre-game run,
    so it gets no kickoff numbers."""
    kick = load_json(KICKOFF_FILE, {})
    changed = False
    for g in games:
        gid = str(g["id"])
        if g["state"] != "pre" and gid not in kick and gid in _pregame["pending"]:
            kick[gid] = {"saved": datetime.now().strftime("%Y-%m-%dT%H:%M"),
                         "make": {t: round(p, 1) for t, p in _pregame["make"].items() if p >= 0.05}}
            if gid in _pregame.get("swing", {}):
                kick[gid]["swing"] = _pregame["swing"][gid]
            if gid in _pregame.get("div", {}):
                kick[gid]["div"] = _pregame["div"][gid]
            changed = True
    if changed:
        KICKOFF_FILE.parent.mkdir(parents=True, exist_ok=True)
        KICKOFF_FILE.write_text(json.dumps(kick), encoding="utf-8")
    _pregame["make"] = dict(make)
    _pregame["pending"] = {str(g["id"]) for g in games if g["state"] == "pre"}
    return kick


def positions(teams, games):
    """Today's standings with the real tiebreakers: ({team: 'E1'..'W1' for
    division leaders, 'WC1'..'WC3' for the wild cards}, {division: teams in
    order}, {team: conference seed 1-16}, Records with real scores)."""
    outcomes = {g["id"]: g["outcome"] for g in games if g["outcome"] is not None}
    scores = {g["id"]: (g["home_score"], g["away_score"]) for g in games if g["completed"]}
    recs = NE.Records(teams, games, outcomes, scores)
    tb = NE.Tiebreaker(recs, full_info=True)
    out, div_orders, conf_rank = {}, {}, {}
    for conf in NE.CONFERENCES:
        _, snap = NE.seed_conference(tb, conf)
        for i, t in enumerate(snap["seeds"][:NE.PLAYOFF_SEEDS]):
            out[t] = (teams[t]["div"].split()[1][0] + "1") if i < NE.DIVISION_SEEDS else f"WC{i - NE.DIVISION_SEEDS + 1}"
        div_orders.update(snap["division_orders"])
        rest = [t for t in snap["pool_order"] if t not in snap["seeds"]]
        conf_rank.update({t: i + 1 for i, t in enumerate(snap["seeds"] + rest)})
    return out, div_orders, conf_rank, recs


def streak(games, t):
    """'W3' / 'L1' / 'T1' from the team's latest results."""
    res = [("T" if g["outcome"] == "T" else "W" if g["outcome"] == ("H" if g["home"] == t else "A") else "L")
           for g in sorted((g for g in games if g["outcome"] is not None and t in (g["home"], g["away"])), key=lambda g: g["date"])]
    if not res:
        return "&ndash;"
    n = next((i for i, c in enumerate(reversed(res)) if c != res[-1]), len(res))
    return f"{res[-1]}{n}"


def _moves(sw, now, teams, a_key, b_key):
    """[(team, swing, now, if home wins, if away wins, beyond noise)] for
    teams whose chance moves at least MIN_SWING points between results."""
    out = []
    for t in teams:
        ih, ia = sw[a_key].get(t, 0.0), sw[b_key].get(t, 0.0)
        d = ih - ia
        if abs(d) >= MIN_SWING:
            # Sampling noise of the difference; under two of those it may be luck.
            ph, pa = ih / 100.0, ia / 100.0
            se = 100.0 * ((ph * (1 - ph) / sw["n_home"] + pa * (1 - pa) / sw["n_away"]) ** 0.5)
            out.append((t, d, now.get(t, 0.0), ih, ia, abs(d) >= 2.0 * max(se, 0.25)))
    return out


def game_swing(sim, gid, p, teams):
    """(playoff-odds lines for the card, leverage, too lopsided to measure).
    Leverage = the playoff swings plus DIV_WEIGHT x the division-title
    swings (only those beyond sampling noise), times how uncertain the game
    is (1 for a coin flip)."""
    sw = sim["swing"].get(gid)
    if min(p, 1.0 - p) < RARE_UPSET or not sw or not sw["n_home"] or not sw["n_away"]:
        return [], 0.0, min(p, 1.0 - p) < RARE_UPSET
    deltas = _moves(sw, sim["make"], teams, "if_home", "if_away")
    div_moves = _moves(sw, sim["div"], teams, "div_if_home", "div_if_away")
    swing = sum(abs(x[1]) for x in deltas if x[5]) + DIV_WEIGHT * sum(abs(x[1]) for x in div_moves if x[5])
    return sorted(deltas, key=lambda x: (not x[5], -abs(x[1]))), swing * 4.0 * p * (1.0 - p), False


# ---------- movement baselines ----------
# Odds before an earlier cut-off, from the same ratings with every game from
# the cut-off on treated as unplayed. Kept in data/baselines.json so a restart
# shows the same arrows; recomputed when the cut-off moves.
BASE_FILE = ROOT / "data" / "baselines.json"
BASE_VERSION = 1


def unplayed(g):
    x = dict(g)
    x.update(outcome=None, completed=False, live=False, state="pre", home_score=0, away_score=0)
    return x


def baseline_make(key, make_fn):
    """{team: playoff chance} for a baseline key, computed once per key."""
    store = load_json(BASE_FILE, {})
    kind = key.split("|")[0]
    hit = store.get(kind)
    if hit and hit.get("key") == key:
        return hit["make"]
    make = make_fn()
    store[kind] = {"key": key, "make": make}
    BASE_FILE.parent.mkdir(parents=True, exist_ok=True)
    BASE_FILE.write_text(json.dumps(store), encoding="utf-8")
    return make


def move_cell(v, t, kind):
    """Change in the playoff chance (percentage points) since a baseline:
    colored arrow for the recent one, small gray for the season."""
    base = (v.get("base") or {}).get(kind)
    if not base:
        return ""
    d = v["sim"]["make"].get(t, 0.0) - base.get(t, 0.0)
    if abs(d) < 0.5:
        return '<span class="zero">&ndash;</span>'
    arrow, n = ("&#9650;", d) if d > 0 else ("&#9660;", -d)
    if kind == "season":
        return f'<span class="szn">{arrow}{n:.0f}</span>'
    return f'<span class="mv {"up" if d > 0 else "down"}">{arrow}{n:.0f}</span>'



def baselines(src, r, home):
    """Before this week's games (last week's, until this week's first game
    is played) and before the season."""
    games, week = src["games"], src["week"]
    started = any(g["completed"] or g["state"] == "in" for g in games if g["week"] == week)
    cut = week if started else week - 1

    def make_before(w):
        gs = [unplayed(g) if g["week"] >= w else g for g in games]
        return S.Season(src["teams"], gs, r, home).run(SIMS)["make"]
    out = {"cut": cut}
    if cut >= 2:
        out["week"] = baseline_make(f"week|{src['season']}|{cut}|v{BASE_VERSION}", lambda: make_before(cut))
    out["season"] = baseline_make(f"season|{src['season']}|v{BASE_VERSION}", lambda: make_before(1))
    return out


def build_view(src):
    teams, games, week = src["teams"], src["games"], src["week"]
    r, home, parts = S.blend_ratings(games, teams, src["sagarin"], src["sag_home"], src["fpi"])
    season = S.Season(teams, games, r, home)
    week_games = [g for g in games if g["week"] == week]
    watch = [g["id"] for g in week_games if g["outcome"] is None]
    sim = season.run(SIMS, watch=watch)
    kickoff = record_kickoffs(games, sim["make"])
    pos, div_orders, conf_rank, recs = positions(teams, games)
    swings = []
    for g in week_games:
        if g["outcome"] is not None:
            continue
        p = season.p[g["id"]]
        deltas, leverage, rare = game_swing(sim, g["id"], p, teams)
        swings.append({"game": g, "p_home": p * 100.0, "rare": rare, "leverage": leverage, "deltas": deltas})
    # Each upcoming game's own swings, frozen at the start so a final can show
    # this game's effect alone.
    _pregame["swing"] = {str(s["game"]["id"]): [[t, round(ih, 1), round(ia, 1), bool(ok)] for t, _d, _n, ih, ia, ok in s["deltas"]]
                         for s in swings if s["deltas"] and not s["game"].get("live")}
    _pregame["div"] = {}
    for sg in swings:
        sw = sim["swing"].get(sg["game"]["id"])
        if sg["rare"] or sg["game"].get("live") or not sw or not sw["n_home"] or not sw["n_away"]:
            continue
        dm = _moves(sw, sim["div"], teams, "div_if_home", "div_if_away")
        if dm:
            _pregame["div"][str(sg["game"]["id"])] = [[t, round(n, 1), round(ih, 1), round(ia, 1), bool(ok)] for t, _d, n, ih, ia, ok in dm]
    power = sorted(teams, key=lambda t: -r[t])
    return {
        "teams": teams, "games": games, "week": week, "season": src["season"], "fpi": src["fpi"],
        "sag_date": src["sag_date"], "ratings": r, "home": home, "parts": parts, "sim": sim,
        "swings": swings, "kickoff": kickoff, "week_games": week_games,
        "pos": pos, "div_orders": div_orders, "conf_rank": conf_rank,
        "power_rank": {t: i + 1 for i, t in enumerate(power)}, "power": power,
        "rec": {t: recs.wlt(t) for t in teams},
        "div_rec": {t: recs.wlt(t, lambda o, t=t: recs.same_div(t, o)) for t in teams},
        "conf_rec": {t: recs.wlt(t, lambda o, t=t: recs.same_conf(t, o)) for t in teams},
        "pct": {t: recs.pct(t) for t in teams}, "pf_pa": {t: recs.pf_pa(t) or (0, 0) for t in teams},
        "streak": {t: streak(games, t) for t in teams},
        "base": baselines(src, r, home), "p": dict(season.p),
    }


def fingerprint(src):
    games = tuple((g["id"], g["home_score"], g["away_score"], g["state"], g.get("period"), g.get("clock"), g.get("spread"))
                  for g in src["games"])
    return hash((games, json.dumps(src.get("fpi"), sort_keys=True), json.dumps(src.get("sagarin"), sort_keys=True)))


def poll_loop():
    src = {}
    last_full = last_sag = 0.0
    last_key = None
    while True:
        try:
            now = time.time()
            if "teams" not in src:
                src["teams"] = D.fetch_teams()
            season, stype, week = NE.fetch_current_week()
            if stype == 1:
                week = 1
            elif stype in (3, 4):
                week = NE.SEASON_WEEKS
            if now - last_full > FULL_POLL or "weeks" not in src:
                src["weeks"] = {w: D.fetch_week(season, w) for w in range(1, NE.SEASON_WEEKS + 1)}
                src["fpi"] = D.fetch_fpi(season)
                last_full = now
            else:
                src["weeks"][week] = D.fetch_week(season, week)
            if now - last_sag > SAGARIN_POLL or "sagarin" not in src:
                src["sagarin"], src["sag_home"], src["sag_date"] = D.fetch_sagarin(src["teams"])
                last_sag = now
            src.update(season=season, week=week, games=[g for w in sorted(src["weeks"]) for g in src["weeks"][w]])
            # Rerun the simulations only when something they read changed.
            key = fingerprint(src)
            if key != last_key:
                view = build_view(src)
                state.store(view=view)
                log_picks(pick_rows(view), PICKS_FILE)
                last_key = key
            else:
                state.store()
        except Exception as exc:
            traceback.print_exc()
            state.store(error=str(exc))
        time.sleep(LIVE_POLL)

# ---------- html helpers ----------

def esc(s):
    return escape(str(s))


def hexcol(c, fallback="555555"):
    c = (c or fallback).lstrip("#")
    return "#" + (c if len(c) == 6 else fallback)


def nick(v, t):
    return v["teams"][t]["nick"]


def abbr(v, t):
    return v["teams"][t]["abbr"]


def logo(v, t, size=20):
    url = v["teams"][t].get("logo")
    return f'<img class="logo" src="{esc(url)}" width="{size}" height="{size}" alt="">' if url else '<span class="logo"></span>'


def pct(x, digits=0):
    if x is None:
        return "&ndash;"
    if 99.5 <= x < 100:
        return "&gt;99%"
    if 0 < x < 0.5:
        return "&lt;1%"
    # halves round up, as the GDN apps do (Python's format rounds them to even)
    q = 10 ** digits
    return f"{math.floor(round(x * q, 6) + 0.5) / q:.{digits}f}%"


def heat(x):
    """Background for a probability cell: clear at 0, deep green at 100."""
    if not x:
        return ""
    a = min(1.0, x / 100.0) * 0.85 + 0.08
    return f'style="background:rgba(22,163,74,{a:.2f});color:{"#fff" if x > 55 else "inherit"}"'


def fmt_rec(w, l, t):
    return f"{w}-{l}-{t}" if t else f"{w}-{l}"


def rec(v, t):
    return fmt_rec(*v["rec"][t])


def full_rec(v, t):
    """'4-1, 2-0' = overall, division."""
    return f"{rec(v, t)}, {fmt_rec(*v['div_rec'][t])}"


def pos_tag(v, t):
    """E1 / N1 / S1 / W1 for division leaders, WC1-WC3 for the wild cards."""
    p = v["pos"].get(t)
    if not p:
        return ""
    what = f"{v['teams'][t]['div']} leader" if not p.startswith("WC") else f"{v['teams'][t]['conf']} wild card {p[2]}"
    return f'<span class="prk" title="{esc(what)}, if the season ended today">{p}</span>'


def team_cell(v, t, logo_first=True):
    name = (f'<span class="tn"><span class="tline">{pos_tag(v, t)}{esc(nick(v, t))}</span>'
            f'<small class="trec">{full_rec(v, t)}</small></span>')
    return f"{logo(v, t)}{name}" if logo_first else f"{name}{logo(v, t)}"


def fmt_time(g):
    try:
        dt = datetime.fromisoformat(g["date"].replace("Z", "+00:00")).astimezone()
        return dt.strftime("%a %I:%M %p").replace(" 0", " ")
    except Exception:
        return ""


def line_text(v, g):
    if g.get("spread") is None:
        return ""
    if not g["spread"]:
        return "PK"
    fav = g["home"] if g["spread"] < 0 else g["away"]
    return f"{abbr(v, fav)} -{abs(g['spread']):g}"


def div_tag(v, g):
    h, a = v["teams"][g["home"]], v["teams"][g["away"]]
    return f'<span class="dtag">{esc(h["div"])}</span>' if h["div"] == a["div"] else ""

# ---------- pages ----------

def seed_strip(v, t):
    """Seven cells, seeds 1-7: darker = likelier."""
    sd = v["sim"]["seeds"].get(t, {})
    cells = []
    for s in range(1, NE.PLAYOFF_SEEDS + 1):
        p = sd.get(s, 0.0)
        a = 0.0 if p < 0.5 else min(1.0, p / 60.0) * 0.9 + 0.1
        cells.append(f'<span class="sc" style="background:rgba(22,163,74,{a:.2f})" title="Seed {s}: {pct(p, 1)}">{s if p >= 0.5 else ""}</span>')
    return '<span class="strip">' + "".join(cells) + "</span>"


def render_standings(v, mode="today"):
    sim = v["sim"]
    projected = mode == "projected"
    panels = []
    for div in NE.DIVISIONS:
        if projected:
            order = sorted((t for t in v["teams"] if v["teams"][t]["div"] == div),
                           key=lambda t: (-sim["div"][t], -sim["avg_wins"][t]))
        else:
            order = v["div_orders"][div]
        rows = []
        for i, t in enumerate(order):
            pf, pa = v["pf_pa"][t]
            w, l, tie = v["rec"][t]
            seed = v["conf_rank"].get(t)
            rows.append(f"""<tr class="{'in-field' if t in v['pos'] else ''}">
  <td class="rk">{i + 1}</td>
  <td class="team">{logo(v, t)}{pos_tag(v, t)}<span class="nm">{esc(nick(v, t))}</span></td>
  <td class="num">{w}</td><td class="num">{l}</td><td class="num">{tie}</td><td class="num">{f'{v["pct"][t]:.3f}'.lstrip('0') if w + l + tie else '&ndash;'}</td>
  <td>{fmt_rec(*v['div_rec'][t])}</td><td>{fmt_rec(*v['conf_rec'][t])}</td>
  <td class="num">{pf}</td><td class="num">{pa}</td><td class="num {'up' if pf > pa else 'down' if pf < pa else ''}">{pf - pa:+d}</td>
  <td>{v['streak'][t]}</td><td class="num cf">{seed or '&ndash;'}</td>
  <td class="num sep-l">{sim['avg_wins'][t]:.1f}</td>
  <td class="num" {heat(sim['div'][t])}>{pct(sim['div'][t])}</td>
  <td class="num" {heat(sim['make'][t])}>{pct(sim['make'][t])}</td>
</tr>""")
        panels.append(f"""<div class="dpanel"><h3 class="conf-h">{esc(div)}</h3>
<table class="stand"><thead><tr><th>#</th><th class="l">Team</th><th>W</th><th>L</th><th>T</th><th>Pct</th><th>Div</th><th>Conf</th><th>PF</th><th>PA</th><th>Diff</th><th>Strk</th><th title="Conference rank with the real tiebreakers">Conf #</th>
<th class="sep-l">Proj W</th><th>Div Title</th><th>Playoffs</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>""")
    toggle = (f'<div class="seg"><a href="/" class="{"" if projected else "on"}">Today</a>'
              f'<a href="/?mode=projected" class="{"on" if projected else ""}">Projected Finish</a></div>')
    note = ("Each division ordered by its chance to win the division, then projected wins, from "
            f"{sim['n']:,} simulations." if projected else
            "Ordered with the NFL's real division tiebreakers.")
    return f"""<div class="title-row"><h2>Division standings</h2>{toggle}</div>
<p class="note">{note} Shaded rows hold a playoff spot today (E1/N1/S1/W1 = division leaders, WC = wild cards). Conf # = where the team would be seeded in its conference today (1&ndash;7 make the playoffs). Proj W, Div Title and Playoffs come from the simulations.</p>
<div class="divgrid">{''.join(panels)}</div>"""


def render_odds(v):
    sim = v["sim"]
    cut = (v.get("base") or {}).get("cut", 0)
    wk = f"Week {cut}&rsquo;s" if cut else "this week&rsquo;s"
    fpi = v["fpi"]
    out = []
    for conf in NE.CONFERENCES:
        rows = []
        order = sorted((t for t in v["teams"] if v["teams"][t]["conf"] == conf),
                       key=lambda t: (-sim["make"][t], -sim["div"][t], -sim["avg_wins"][t]))
        for t in order:
            f = fpi.get(t) or {}
            rows.append(f"""<tr class="{'in-field' if t in v['pos'] else ''}">
  <td class="team">{logo(v, t)}{pos_tag(v, t)}<span class="nm">{esc(nick(v, t))}</span><span class="cf">{esc(v['teams'][t]['div'].split()[1])}</span></td>
  <td>{rec(v, t)}</td><td class="num">{sim['avg_wins'][t]:.1f}</td>
  <td class="num" {heat(sim['make'][t])}>{pct(sim['make'][t])}</td><td class="chg">{move_cell(v, t, "week")}</td><td class="chg">{move_cell(v, t, "season")}</td>
  <td class="num" {heat(sim['div'][t])}>{pct(sim['div'][t])}</td>
  <td class="num" {heat(sim['top'][t])}>{pct(sim['top'][t])}</td>
  <td>{seed_strip(v, t)}</td>
  <td class="num" {heat(sim['conf'][t])}>{pct(sim['conf'][t])}</td>
  <td class="num" {heat(sim['sb'][t])}>{pct(sim['sb'][t])}</td>
  <td class="num espn">{pct(f.get('playoff_pct'))}</td>
</tr>""")
        out.append(f"""<h3 class="conf-h">{conf}</h3>
<table class="odds"><thead><tr><th class="l">Team</th><th>Rec</th><th>Proj W</th><th>Playoffs</th><th title="Change in the playoff chance since before {wk} games (percentage points)">Wk</th><th title="Change since before the season (percentage points)">Szn</th><th>Division</th><th>#1 Seed</th><th>Seeds 1&ndash;7</th><th>Conf Title</th><th>Super Bowl</th><th>ESPN</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table>""")
    return f"""<div class="title-row"><h2>Playoff odds</h2></div>
<p class="note">Wk = change in the playoff chance since before {wk} games; Szn = since before the season (same ratings, later games treated as unplayed). From {sim['n']:,} simulations of the rest of the season and the playoffs, with the NFL's real tiebreakers. The #1 seed is the only bye. Shaded rows hold a playoff spot today (E1/N1/S1/W1 = division leaders, WC = wild cards). Seeds 1&ndash;7: darker = likelier (hover for the chance). ESPN = ESPN FPI's own playoff chance, for comparison.</p>
<div class="two">{''.join(out)}</div>"""


# NFL importance = the share of 2025's games this one out-ranks (1-100),
# from tools/importance_2025.py replaying 2025 week by week with this same
# formula: 95+ = top 5% of games, 80+ = next 15%, 50+ = next 30%.
IMPORTANCE_TIERS = [(95, "Platinum", "t-plat"), (80, "Gold", "t-gold"), (50, "Silver", "t-silv"), (1, "Bronze", "t-brnz")]
IMPORTANCE_LEGEND = " ".join(f'<span class="imp {c}">{n} {lo}+</span>' for lo, n, c in IMPORTANCE_TIERS)
IMPORTANCE_CUTS = [0, 0, 0, 0, 0, 2.8, 3.6, 5, 6.4, 11.5, 11.8, 14.7, 16.2, 18.9, 19.5, 23.3, 23.7, 24.1, 25.7, 27.2, 28.9, 31.3, 31.5, 32.8, 36.1, 36.7, 37.7, 39.2, 39.6, 40.1, 41, 42.5, 43.6, 44.4, 44.9, 45.5, 46.6, 47.5, 48.3, 48.4, 48.7, 49.6, 50.4, 50.9, 51.1, 52.1, 52.9, 54.1, 54.9, 55.8, 56.3, 57.8, 59.8, 60.6, 60.7, 61.8, 62.5, 62.7, 64.8, 65.9, 66.2, 66.5, 67.4, 68, 68.3, 69.7, 70.4, 70.9, 71.5, 71.9, 72.5, 72.8, 73.5, 73.9, 74.5, 74.8, 75.6, 76.8, 78.4, 79.1, 80, 80.6, 81.8, 82.8, 83.7, 83.9, 85.1, 86, 87.9, 88.3, 91.5, 94.6, 97.2, 97.7, 99.5, 104.8, 117.5, 129.4, 163.5]   # 2025 leverage at the 1st..99th percentile


def importance(leverage):
    return 1 + sum(1 for c in IMPORTANCE_CUTS if leverage > c)


def importance_badge(leverage, rank):
    score = importance(leverage)
    name, cls = next((n, c) for lo, n, c in IMPORTANCE_TIERS if score >= lo)
    return f'<span class="imp {cls}" title="{name} &middot; importance {score}/100 &middot; #{rank} this week">{score}</span>'


def render_week(v, sort="importance"):
    by_time = sort == "time"
    cards, lopsided = [], []
    ranked = sorted((s for s in v["swings"] if not (s["rare"] and s["game"]["state"] != "in")), key=lambda s: -s["leverage"])
    rank = {id(s): i + 1 for i, s in enumerate(ranked)}
    order_key = (lambda s: (s["game"]["date"], -s["leverage"])) if by_time else \
        (lambda s: (s["game"]["state"] != "in", -s["leverage"], s["game"]["date"]))
    for s in sorted(v["swings"], key=order_key):
        g = s["game"]
        live = g["state"] == "in"
        if s["rare"] and not live and not by_time:
            lopsided.append(s)
            continue
        h, a = g["home"], g["away"]
        ph = s["p_home"]
        status = f'<span class="live"><span class="blip"></span>{esc(g.get("status_detail"))}</span>' if live else esc(fmt_time(g))
        hc, ac = hexcol(v["teams"][h]["color"]), hexcol(v["teams"][a]["color"])
        kick = (v["kickoff"].get(str(g["id"])) or {}).get("make") if live else None
        nowcls = lambda t, m: "" if kick is None else ("up" if m - kick.get(t, 0.0) >= 0.5 else ("down" if m - kick.get(t, 0.0) <= -0.5 else ""))
        nowcell = lambda t, m: (f'<span class="now">{pct(m)} now</span>' if kick is None else
                                f'<span class="now"><span class="kick">{pct(kick.get(t, 0.0))} &rarr;</span> <span class="{nowcls(t, m)}">{pct(m)}</span></span>')
        deltas = "".join(
            f'<div class="delta{"" if sure else " noise"}{" kicked" if kick is not None else ""}">{logo(v, t, 16)}'
            f'<span class="nm">{pos_tag(v, t)}{esc(nick(v, t))}</span>{nowcell(t, m)}'
            f'<span class="out {"up" if ia > ih else "down"}">{abbr(v, a)} win &rarr; {pct(ia)}</span>'
            f'<span class="out {"up" if ih >= ia else "down"}">{abbr(v, h)} win &rarr; {pct(ih)}</span></div>'
            for t, d, m, ih, ia, sure in s["deltas"][:6])
        if s["rare"]:
            deltas = '<div class="quiet">Too lopsided for the upset to be measured reliably.</div>'
        elif kick is not None and deltas:
            deltas = '<div class="khead">playoff chance: kickoff &rarr; now</div>' + deltas
        score = f'{g["away_score"]}&ndash;{g["home_score"]}' if live else ""
        cards.append(f"""<div class="gcard{' live-card' if live else ''}" data-teams="{search_keys(v, h, a)}">
  <div class="gtop">{importance_badge(s["leverage"], rank[id(s)])}{status}{div_tag(v, g)}<span class="tv">{esc(g.get('tv') or '')}</span><span class="spread">{esc(line_text(v, g))}</span></div>
  <div class="gteams"><span>{team_cell(v, a)}</span><span class="score">{score}</span><span class="home">{team_cell(v, h, False)}</span></div>
  <div class="wpbar"><div style="flex:{100 - ph:.1f};background:{ac}"></div><div style="flex:{ph:.1f};background:{hc}"></div></div>
  <div class="wplab"><span>{100 - ph:.0f}%</span><span>win chance{' &middot; ' + esc(g['venue']) if g.get('neutral') else ''}</span><span>{ph:.0f}%</span></div>
  <div class="deltas">{deltas or '<div class="quiet">No team&rsquo;s playoff odds move even half a point either way.</div>'}</div>
</div>""")
    order_note = ("Games in kickoff order; live games are outlined in green." if by_time else
                  "Games in order of importance; once games kick off, the live ones move to the top (still by importance) and are outlined in green.")
    return f"""<div class="title-row"><h2>Week {v['week']}: games that move the playoff picture</h2>{search_box("/week", sort)}</div>
<div id="tsearch-none" class="note tsnone" hidden></div>
<p class="note">{order_note} The badge is each game's importance, 1&ndash;100: how far the result moves teams' playoff chances, weighted by how uncertain the game is, with division-title swings counted at half weight. The score is the share of 2025's games this one out-ranks, so 90 = more important than 90% of last season's games. {IMPORTANCE_LEGEND} Each line shows a team's playoff chance now, and what it becomes with each result (green = the result that team should root for). Faded lines could be random noise in the simulations. Tags before names are today's playoff spots: E1/N1/S1/W1 = division leaders, WC1&ndash;3 = wild cards. Records: overall, division.</p>
<div class="ggrid">{''.join(cards) or '<p class="note">No games left this week.</p>'}</div>{render_finals(v)}{render_lopsided(v, lopsided)}
{SEARCH_SCRIPT % ("nflWeekSearch", "this week")}"""


def search_keys(v, *ids):
    """Lower-case names a team search matches (nickname, full name, abbreviation)."""
    out = []
    for t in ids:
        i = v["teams"].get(t) or {}
        out += [i.get("nick", ""), i.get("name", ""), i.get("abbr", "")]
    return esc(" | ".join(s.lower() for s in out if s))


SORT_LABELS = (("importance", "Importance"), ("time", "Start Time"))


def search_box(path, sort):
    """Team search plus the Importance / Start Time switch for a games page."""
    toggle = '<div class="seg">' + "".join(
        f'<a href="{path}?sort={k}" class="{"on" if sort == k else ""}">{lab}</a>' for k, lab in SORT_LABELS) + "</div>"
    return ('<div class="tsearch"><input id="tsearch" type="search" placeholder="Find a team&rsquo;s game&hellip;" autocomplete="off">'
            '<span id="tsearch-msg" class="tsmsg"></span></div>' + toggle)


SEARCH_SCRIPT = """<script>
(function() {
  var box = document.getElementById('tsearch'), msg = document.getElementById('tsearch-msg'),
      none = document.getElementById('tsearch-none'), KEY = '%s';
  function esc(s) { return s.replace(/&/g, '&amp;').replace(/</g, '&lt;'); }
  function run() {
    var q = box.value.trim().toLowerCase(), shown = 0;
    try { sessionStorage.setItem(KEY, box.value); } catch (e) {}
    document.querySelectorAll('[data-teams]').forEach(function(el) {
      var hit = !q || el.getAttribute('data-teams').indexOf(q) >= 0;
      el.style.display = hit ? '' : 'none';
      el.classList.toggle('found', !!q && hit);
      if (hit) shown++;
    });
    msg.textContent = q ? (shown ? shown + (shown === 1 ? ' game' : ' games') : '') : '';
    none.hidden = !(q && !shown);
    if (q && !shown) none.innerHTML = 'No game for &ldquo;' + esc(box.value) + '&rdquo; %s.';
  }
  try { box.value = sessionStorage.getItem(KEY) || ''; } catch (e) {}
  box.addEventListener('input', run); run();
})();
</script>"""


def render_finals(v):
    """This week's finished games: who moved most since kickoff (the change
    includes every other result since then)."""
    make = v["sim"]["make"]
    cards = []
    for g in sorted((g for g in v["week_games"] if g["outcome"] is not None), key=lambda g: g["date"], reverse=True):
        kick = (v["kickoff"].get(str(g["id"])) or {}).get("make")
        a, h = g["away"], g["home"]
        rows = ""
        snap = v["kickoff"].get(str(g["id"])) or {}
        if kick is not None:
            if snap.get("swing") and g["home_score"] != g["away_score"]:
                home_won = g["home_score"] > g["away_score"]
                moved = [(t, kick.get(t, 0.0), ih if home_won else ia, make.get(t, 0.0), ok) for t, ih, ia, ok in snap["swing"]]
            else:
                moved = [(t, kick.get(t, 0.0), make.get(t, 0.0), make.get(t, 0.0), True) for t in (h, a)]
            moved.sort(key=lambda x: (not x[4], -abs(x[2] - x[1])))
            rows = "".join(
                f'<div class="fmove{"" if ok else " noise"}">{logo(v, t, 16)}<span class="nm">{pos_tag(v, t)}{esc(nick(v, t))}</span>'
                f'<span class="kick">{pct(k)}</span><span class="arr">&rarr;</span><span class="now">{pct(r)}</span>'
                f'<span class="{"up" if r > k else "down"}">{"+" if r > k else "&minus;"}{abs(r - k):.0f}</span>'
                + (f'<span class="kick" title="playoff chance now, after every result since">now {pct(n)}</span>' if snap.get("swing") and abs(n - r) >= 1 else "")
                + '</div>'
                for t, k, r, n, ok in [m for m in moved if abs(m[2] - m[1]) >= 1.0][:6]) or '<div class="quiet">This result didn&rsquo;t move anyone&rsquo;s playoff odds a point.</div>'
        else:
            rows = (f'<div class="quiet">Playoff chance now: {esc(nick(v, a))} {pct(make[a])}, {esc(nick(v, h))} {pct(make[h])} '
                    f'(no kickoff numbers &ndash; the predictor wasn&rsquo;t running before this game).</div>')
        if snap.get("div") and kick is not None and g["home_score"] != g["away_score"]:
            home_won, xnow = g["home_score"] > g["away_score"], v["sim"].get("div", {})
            xm = sorted(((t, k, ih if home_won else ia, xnow.get(t, 0.0), ok) for t, k, ih, ia, ok in snap["div"]),
                        key=lambda x: (not x[4], -abs(x[2] - x[1])))
            xrows = "".join(
                f'<div class="fmove{"" if ok else " noise"}">{logo(v, t, 16)}<span class="nm">{pos_tag(v, t)}{esc(nick(v, t))}</span>'
                f'<span class="kick">{pct(k)}</span><span class="arr">&rarr;</span><span class="now">{pct(r)}</span>'
                f'<span class="{"up" if r > k else "down"}">{"+" if r > k else "&minus;"}{abs(r - k):.0f}</span>'
                + (f'<span class="kick" title="chance now, after every result since">now {pct(n)}</span>' if abs(n - r) >= 1 else "")
                + '</div>'
                for t, k, r, n, ok in [m for m in xm if abs(m[2] - m[1]) >= 1.0][:6])
            if xrows:
                rows += '<div class="khead">division title chance</div>' + xrows
        cards.append(f"""<div class="gcard">
  <div class="gtop"><span>Final{'/OT' if 'OT' in (g.get('status_detail') or '') else ''}</span>{div_tag(v, g)}<span class="tv">{esc(g.get('tv') or '')}</span></div>
  <div class="gteams"><span>{team_cell(v, a)}</span><span class="score">{g["away_score"]}&ndash;{g["home_score"]}</span><span class="home">{team_cell(v, h, False)}</span></div>
  <div class="deltas">{rows}</div>
</div>""")
    if not cards:
        return ""
    return f"""<h3 class="lop-h">Final: what each result did</h3>
<p class="note">Each team&rsquo;s playoff chance at kickoff &rarr; with this result, from the simulations run just before the game: this game&rsquo;s own effect only; up to six teams it moved 1 point or more. &ldquo;now&rdquo; (when different) also counts every other result since. Division lines: the same for each team&rsquo;s chance of winning its division. Faded = small enough to be simulation noise. Games whose pregame numbers weren&rsquo;t saved (and ties) show just the two teams&rsquo; change since kickoff.</p>
<div class="ggrid">{''.join(cards)}</div>"""


def render_lopsided(v, games):
    if not games:
        return ""
    rows = []
    for s in sorted(games, key=lambda s: s["game"]["date"]):
        g = s["game"]
        h, a = g["home"], g["away"]
        ph = s["p_home"]
        rows.append(f"""<tr><td class="l">{esc(fmt_time(g))}</td><td class="l">{esc(g.get('tv') or '')}</td>
<td class="team">{logo(v, a, 16)}{pos_tag(v, a)}{esc(nick(v, a))} <span class="trec">{full_rec(v, a)}</span></td><td class="num">{100 - ph:.0f}%</td>
<td class="c">at</td><td class="team">{logo(v, h, 16)}{pos_tag(v, h)}{esc(nick(v, h))} <span class="trec">{full_rec(v, h)}</span></td><td class="num">{ph:.0f}%</td><td class="num">{esc(line_text(v, g))}</td></tr>""")
    return f"""<h3 class="lop-h">Lopsided games</h3>
<p class="note">The underdog wins too rarely in the simulations to measure what an upset would do to the playoff race. Win chances shown.</p>
<table class="lop"><thead><tr><th class="l">Kickoff</th><th class="l">TV</th><th class="l">Visitor</th><th>Win</th><th></th><th class="l">Home</th><th>Win</th><th>Line</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table>"""


def projected_seeds(v, conf):
    """Most likely seeding: each division's likeliest winner, ordered by
    their chance at the top seed, then projected wins; then the three
    likeliest wild cards from everyone else."""
    sim = v["sim"]
    ct = [t for t in v["teams"] if v["teams"][t]["conf"] == conf]
    winners = []
    for d in sorted({v["teams"][t]["div"] for t in ct}):
        winners.append(max((t for t in ct if v["teams"][t]["div"] == d), key=lambda t: (sim["div"][t], sim["avg_wins"][t])))
    winners.sort(key=lambda t: (-sim["top"][t], -sim["avg_wins"][t]))
    wc_chance = {t: sim["make"][t] - sim["div"][t] for t in ct if t not in winners}
    wcs = sorted(wc_chance, key=lambda t: (-wc_chance[t], -sim["avg_wins"][t]))[:3]
    return winners + wcs


def bbox(v, seed, t, note):
    c = hexcol(v["teams"][t]["color"])
    txt = "#000" if (int(c[1:3], 16) * 299 + int(c[3:5], 16) * 587 + int(c[5:7], 16) * 114) / 1000 > 150 else "#fff"
    return (f'<div class="bbox" style="background:{c};color:{txt}"><span class="seed">{seed}</span>{logo(v, t, 20)}'
            f'<span class="bn">{esc(nick(v, t))}</span><span class="bp">{note}</span></div>')


def render_bracket(v):
    sim = v["sim"]
    cols = []
    for conf in NE.CONFERENCES:
        s = projected_seeds(v, conf)
        seed_p = lambda i: sim["seeds"].get(s[i], {}).get(i + 1, 0.0)
        top = f"""<div class="round"><div class="lbl">Bye</div>{bbox(v, 1, s[0], pct(seed_p(0)) + " #1")}</div>"""
        games = "".join(f"""<div class="bgame"><div class="lbl">Wild Card: {h} vs {a}</div>{bbox(v, h, s[h - 1], pct(seed_p(h - 1)) + f" #{h}")}{bbox(v, a, s[a - 1], pct(seed_p(a - 1)) + f" #{a}")}</div>"""
                        for h, a in ((2, 7), (3, 6), (4, 5)))
        champs = sorted((t for t in v["teams"] if v["teams"][t]["conf"] == conf), key=lambda t: -sim["conf"][t])[:6]
        chips = "".join(f'<span class="chip">{logo(v, t, 16)}{esc(nick(v, t))} {pct(sim["conf"][t])} <span class="cf">SB {pct(sim["sb"][t])}</span></span>' for t in champs)
        common = sorted(((k, p) for k, p in sim["wc_matchups"].items() if v["teams"][k[0]]["conf"] == conf), key=lambda x: -x[1])[:5]
        crow = "".join(f'<tr><td class="team">{logo(v, h, 16)}{esc(nick(v, h))}</td><td class="c">vs</td><td class="team">{logo(v, a, 16)}{esc(nick(v, a))}</td><td class="num">{pct(p, 1)}</td></tr>'
                       for (h, a), p in common)
        cols.append(f"""<div class="bconf"><h3>{conf}</h3>{top}{games}
<h3 class="sub-h">Conference title (and Super Bowl) chances</h3><div>{chips}</div>
<h3 class="sub-h">Most common Wild Card games</h3><table class="ctab"><tbody>{crow}</tbody></table></div>""")
    return f"""<div class="title-row"><h2>Projected bracket</h2></div>
<p class="note">Each division's likeliest winner (ordered by chance at the #1 seed, then projected wins), then the three likeliest wild cards. The percentage is the chance of that exact seed. The bracket is re-seeded after the Wild Card round: the #1 seed hosts the lowest seed left. Division winners keep seeds 1&ndash;4 whatever their record.</p>
<div class="bracket">{''.join(cols)}</div>"""

START_KEY = "date"
WATCH_KEY = "week_games"
WATCH_WORD = "this-week"
MY_TEAM_KEY = "nflMyTeam"
ROOT_NOTE = ("This week&rsquo;s games, ranked by how much they move this team&rsquo;s playoff and division chances "
             "(its own game first), weighted by how uncertain each game is.")


def is_live(g):
    return g["state"] == "in"


def status_label(g):
    return g.get("status_detail") or "Live"


def result_letter(g, t, mine, theirs):
    return "W" if mine > theirs else ("L" if mine < theirs else "T")


def my_record(v, t):
    return f'{full_rec(v, t)} &middot; {esc(v["teams"][t]["div"])}'


def my_tiles(v, t):
    sim, base = v["sim"], (v.get("base") or {}).get("week") or {}
    d = sim["make"].get(t, 0.0) - base.get(t, sim["make"].get(t, 0.0))
    return [("Playoffs", pct(sim["make"][t])), ("Since last wk", (f'{"+" if d >= 0 else "&minus;"}{abs(d):.0f}' if abs(d) >= 0.5 else "&ndash;")),
            ("Division", pct(sim["div"][t])), ("#1 seed", pct(sim["top"][t])), ("Proj wins", f'{sim["avg_wins"][t]:.1f}'),
            ("Super Bowl", pct(sim["sb"][t])), ("Power #", str(v["power_rank"].get(t, "&ndash;")))]


# ---------- My Team ----------
MY_TEAM_ROWS = 10


def team_games(v, t):
    return [g for g in v["games"] if t in (g["home"], g["away"])]


def when_text(g):
    """'Sun 12/7, 1:00 PM' in local time."""
    try:
        dt = datetime.fromisoformat((g.get(START_KEY) or "").replace("Z", "+00:00")).astimezone()
        day = dt.strftime("%a %m/%d").replace(" 0", " ").replace("/0", "/")
        if dt.hour == 0 and dt.minute == 0:
            return f"{day}, time TBD"
        return f'{day}, {dt.strftime("%I:%M %p").lstrip("0")}'
    except Exception:
        return ""


def win_chance(v, g, t):
    p = v["p"].get(g["id"])
    if p is None:
        return None
    return 100.0 * (p if t == g["home"] else 1.0 - p)


def root_rows(v, team):
    """Watched games ranked by how much they move this team's playoff and
    division chances: [(own, solid, weight, game, (now, if home, if away) x2, root home)]."""
    sim, out = v["sim"], []
    for g in v[WATCH_KEY]:
        if g["completed"]:
            continue
        sw = sim["swing"].get(g["id"])
        if not sw or not sw["n_home"] or not sw["n_away"]:
            continue
        own = team in (g["home"], g["away"])
        nh, na = sw["n_home"], sw["n_away"]

        def move(a, b, now):
            ih, ia = sw[a].get(team, 0.0), sw[b].get(team, 0.0)
            ph, pa = ih / 100.0, ia / 100.0
            se = 100.0 * ((ph * (1 - ph) / nh + pa * (1 - pa) / na) ** 0.5)
            return now.get(team, 0.0), ih, ia, abs(ih - ia) >= 2.0 * max(se, 0.25)
        mk = move("if_home", "if_away", sim["make"])
        dv = move("div_if_home", "div_if_away", sim["div"])
        dm, dd = mk[1] - mk[2], dv[1] - dv[2]
        if not own and not ((abs(dm) >= MIN_SWING and mk[3]) or (abs(dd) >= MIN_SWING and dv[3])):
            continue
        p = v["p"].get(g["id"], 0.5)
        weight = (abs(dm) + DIV_WEIGHT * abs(dd)) * 4.0 * p * (1.0 - p)
        root_home = (team == g["home"]) if own else (dm > 0 if abs(dm) >= MIN_SWING else dd >= 0)
        out.append((own, mk[3] or dv[3] or own, weight, g, mk, dv, root_home))
    out.sort(key=lambda r: (not r[0], not r[1], -r[2]))
    return out[:MY_TEAM_ROWS]


def render_myteam(v, team=None):
    """My Team: pick a team (remembered in the browser), see its odds, its next
    game, which games to root for, and the rest of its schedule."""
    teams = sorted(v["teams"], key=lambda t: v["teams"][t]["name"].lower())
    if team not in v["teams"]:
        team = None
    opts = '<option value="">Pick a team&hellip;</option>' + "".join(
        f'<option value="{esc(t)}"{" selected" if t == team else ""}>{esc(v["teams"][t]["name"])}</option>' for t in teams)
    script = """<script>
(function() {
  var KEY = '%s', sel = document.getElementById('myteam'), cur = %s;
  sel.addEventListener('change', function() {
    if (!sel.value) return;
    try { localStorage.setItem(KEY, sel.value); } catch (e) {}
    location.href = '/myteam?team=' + encodeURIComponent(sel.value);
  });
  if (cur) { try { localStorage.setItem(KEY, cur); } catch (e) {} }
  else { var s = null; try { s = localStorage.getItem(KEY); } catch (e) {}
         if (s) location.replace('/myteam?team=' + encodeURIComponent(s)); }
})();
</script>""" % (MY_TEAM_KEY, json.dumps(team or ""))
    head = f'<div class="title-row"><h2>My Team</h2><select id="myteam" class="mtsel">{opts}</select></div>'
    if not team:
        return head + ('<p class="note">Pick your team: this page then shows its chances, its next game, which games '
                       'to root for, and the rest of its schedule. Your pick is remembered in this browser.</p>') + script
    sim, info = v["sim"], v["teams"][team]
    tiles = "".join(f'<div class="mttile"><div class="mtv">{val}</div><div class="mtl">{lab}</div></div>'
                    for lab, val in my_tiles(v, team))
    card = f"""<div class="mthead">{logo(v, team, 44)}<div><div class="mtname">{esc(info['name'])}</div>
<div class="trec">{my_record(v, team)}</div></div></div>
<div class="mttiles">{tiles}</div>"""

    left = [g for g in team_games(v, team) if not g["completed"]]
    if left:
        g = left[0]
        opp = g["away"] if team == g["home"] else g["home"]
        live = is_live(g)
        wc = win_chance(v, g, team)
        score = f' &middot; {g["away_score"]}&ndash;{g["home_score"]}' if live else ""
        status = f'<span class="live"><span class="blip"></span>{esc(status_label(g))}</span>' if live else esc(when_text(g))
        game_html = (f'<div class="mtgame">{"Now" if live else "Next"}: {status}{score} &middot; {"vs" if team == g["home"] else "at"} '
                     f'{logo(v, opp, 18)}{esc(nick(v, opp))}{f" &middot; <b>{wc:.0f}%</b> to win" if wc is not None else ""}'
                     f'{" &middot; " + esc(g.get("tv")) if g.get("tv") else ""}</div>')
    else:
        game_html = '<div class="mtgame">Regular season over.</div>'

    lines = []
    for own, solid, weight, g, mk, dv, root_home in root_rows(v, team):
        h, a = g["home"], g["away"]
        rt = h if root_home else a
        ab = lambda t: esc(v["teams"][t]["abbr"])

        def outcome(m, label):
            now, ih, ia, _ = m
            if abs(ih - ia) < MIN_SWING:
                return f'<span class="mto quiet">{label}: no real change ({pct(now)})</span>'
            return (f'<span class="mto">{label} {pct(now)} &rarr; <span class="{"up" if ia > ih else "down"}">{pct(ia)}</span> if {ab(a)} / '
                    f'<span class="{"up" if ih >= ia else "down"}">{pct(ih)}</span> if {ab(h)}</span>')
        live = is_live(g)
        status = f'<span class="live"><span class="blip"></span>{esc(status_label(g))}</span>' if live else esc(when_text(g))
        cls = "mtrow" + (" own" if own else "") + ("" if solid else " noise") + (" live-row" if live else "")
        lines.append(f"""<div class="{cls}">
  <div class="mtm">{status} &middot; {logo(v, a, 16)}{esc(nick(v, a))} at {logo(v, h, 16)}{esc(nick(v, h))}</div>
  <div class="mtroot">Root for {logo(v, rt, 16)}<b>{ab(rt)}</b></div>
  <div class="mtouts">{outcome(mk, 'Playoffs')}{outcome(dv, 'Division')}</div>
</div>""")
    make = sim["make"].get(team, 0.0)
    if lines:
        games_html = "".join(lines)
    elif make >= 99.5 or make < 0.5:
        games_html = f'<p class="quiet">{esc(nick(v, team))}&rsquo;s playoff chance is {pct(make)}, so no {WATCH_WORD} game moves it.</p>'
    else:
        games_html = f'<p class="quiet">No {WATCH_WORD} game moves {esc(nick(v, team))}&rsquo;s chances by half a point or more.</p>'

    rows = []
    for g in team_games(v, team):
        opp = g["away"] if team == g["home"] else g["home"]
        where = "vs" if team == g["home"] else "at"
        if g["completed"]:
            mine, theirs = (g["home_score"], g["away_score"]) if team == g["home"] else (g["away_score"], g["home_score"])
            res = result_letter(g, team, mine, theirs)
            right = f'<span class="{"up" if res == "W" else ("down" if res == "L" else "")}">{res} {mine}&ndash;{theirs}</span>'
        else:
            wc = win_chance(v, g, team)
            right = f'<span {heat(wc)} class="wc">{wc:.0f}%</span>' if wc is not None else ""
        rows.append(f'<tr class="{"done" if g["completed"] else ""}"><td class="l">{esc(when_text(g))}</td><td class="l">{where} {logo(v, opp, 16)}{esc(nick(v, opp))}</td><td class="num">{right}</td></tr>')
    sched = (f'<table class="mtsched"><thead><tr><th class="l">When</th><th class="l">Opponent</th><th>Result / win chance</th></tr></thead>'
             f'<tbody>{"".join(rows)}</tbody></table>')
    return f"""{head}{card}{game_html}
<h3 class="lop-h">Root for</h3>
<p class="note">{ROOT_NOTE} Green = the better result for {esc(nick(v, team))}. Faded rows could be random noise in the simulations.</p>
<div class="mtlist">{games_html}</div>
<h3 class="lop-h">Schedule</h3>
<p class="note">Win chances for games left come from the same model as the odds (betting lines where posted).</p>
{sched}{script}"""


# ---------- Track Record ----------
# Every game's last pregame win chance is logged, then graded once it's final.
TRACK_BUCKETS = [(50, 60), (60, 70), (70, 80), (80, 90), (90, 101)]


def log_picks(rows, path):
    """rows: [{id, date, home, away, hn, an, p (pregame home chance or None), final ((hs, as) or None)}]."""
    try:
        log = load_json(path, {})
        changed = False
        for r in rows:
            k = str(r["id"])
            e = log.get(k)
            if r["p"] is not None and r["final"] is None:
                new = {"date": r["date"], "home": r["home"], "away": r["away"], "hn": r["hn"], "an": r["an"], "p": round(r["p"], 4)}
                if e != new:
                    log[k] = new
                    changed = True
            elif e is not None and r["final"] is not None and "hs" not in e:
                e["hs"], e["as"] = r["final"]
                changed = True
        if changed:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(log), encoding="utf-8")
    except Exception:
        traceback.print_exc()


def render_track(v, path, since_note):
    log = load_json(path, {})
    done = sorted((e for e in log.values() if "hs" in e and e["hs"] != e["as"]), key=lambda e: e["date"] or "")
    pending = sum(1 for e in log.values() if "hs" not in e)
    head = '<div class="title-row"><h2>Track Record</h2></div>'
    note = (f'<p class="note">Every game&rsquo;s last pregame win chance from this model (betting lines where it uses them), '
            f'graded once the game is final. {since_note} {pending} game{"s" if pending != 1 else ""} logged and waiting on a result.</p>')
    if not done:
        return head + note + '<p class="quiet">No graded games yet: check back after the next games go final.</p>'
    fav_p = lambda e: max(e["p"], 1.0 - e["p"])
    fav_won = lambda e: (e["hs"] > e["as"]) == (e["p"] >= 0.5)
    n = len(done)
    hits = sum(fav_won(e) for e in done)
    exp = sum(fav_p(e) for e in done)
    brier = sum((e["p"] - (1.0 if e["hs"] > e["as"] else 0.0)) ** 2 for e in done) / n
    tiles = [("Games graded", str(n)), ("Favorite won", f"{hits}&ndash;{n - hits}"), ("Hit rate", f"{100.0 * hits / n:.0f}%"),
             ("Expected", f"{100.0 * exp / n:.0f}%"), ("Brier score", f"{brier:.3f}")]
    tiles_html = "".join(f'<div class="mttile"><div class="mtv">{val}</div><div class="mtl">{lab}</div></div>' for lab, val in tiles)
    rows = []
    for lo, hi in TRACK_BUCKETS:
        b = [e for e in done if lo <= 100.0 * fav_p(e) < hi]
        if not b:
            rows.append(f'<tr><td class="l">{lo}&ndash;{min(hi, 100)}%</td><td class="num">0</td><td class="num">&ndash;</td><td class="num">&ndash;</td><td class="num">&ndash;</td></tr>')
            continue
        w = sum(fav_won(e) for e in b)
        e_ = sum(fav_p(e) for e in b)
        diff = 100.0 * (w - e_) / len(b)
        rows.append(f'<tr><td class="l">{lo}&ndash;{min(hi, 100)}%</td><td class="num">{len(b)}</td><td class="num">{100.0 * e_ / len(b):.0f}%</td>'
                    f'<td class="num"><b>{100.0 * w / len(b):.0f}%</b></td><td class="num {"up" if diff >= 0 else "down"}">{"+" if diff >= 0 else "&minus;"}{abs(diff):.0f}</td></tr>')
    calib = ('<table class="mtsched"><thead><tr><th class="l">Favorite&rsquo;s chance</th><th>Games</th><th>Expected</th><th>Actual</th><th>Diff</th></tr></thead>'
             f'<tbody>{"".join(rows)}</tbody></table>')
    recent = []
    for e in reversed(done[-30:]):
        fav_home = e["p"] >= 0.5
        fav = e["hn"] if fav_home else e["an"]
        ok = fav_won(e)
        recent.append(f'<tr><td class="l">{esc(track_day(e["date"]))}</td><td class="l">{esc(e["an"])} {e["as"]} at {esc(e["hn"])} {e["hs"]}</td>'
                      f'<td class="l">{esc(fav)} {100.0 * fav_p(e):.0f}%</td><td class="num {"up" if ok else "down"}">{"&#10003;" if ok else "&#10007;"}</td></tr>')
    recent_html = ('<table class="mtsched"><thead><tr><th class="l">Date</th><th class="l">Final</th><th class="l">Our favorite</th><th>Right?</th></tr></thead>'
                   f'<tbody>{"".join(recent)}</tbody></table>')
    return f"""{head}{note}<div class="mttiles">{tiles_html}</div>
<h3 class="lop-h">Calibration</h3>
<p class="note">Games grouped by how sure the model was. A well-calibrated model&rsquo;s 70% favorites win about 70% of the time, so Actual should track Expected; small groups bounce around. Brier score: 0 is perfect, 0.250 is a coin flip on every game.</p>
{calib}
<h3 class="lop-h">Latest results</h3>
{recent_html}"""


def track_day(d):
    try:
        return datetime.fromisoformat((d or "").replace("Z", "+00:00")).astimezone().strftime("%a %m/%d").replace(" 0", " ").replace("/0", "/")
    except Exception:
        return d or ""

PICKS_FILE = ROOT / "data" / "picks.json"


def pick_rows(v):
    return [{"id": g["id"], "date": g["date"], "home": g["home"], "away": g["away"], "hn": nick(v, g["home"]), "an": nick(v, g["away"]),
             "p": v["p"].get(g["id"]) if g["state"] == "pre" and not g["completed"] else None,
             "final": (g["home_score"], g["away_score"]) if g["completed"] else None} for g in v["games"]]


def render_trackrecord(v):
    return render_track(v, PICKS_FILE, "Logging began Dec 5, 2026.")


def render_power(v):
    sim, fpi, parts = v["sim"], v["fpi"], v["parts"]
    rows = []
    for i, t in enumerate(v["power"]):
        f = fpi.get(t) or {}
        sg = parts["sagarin"].get(t)
        fp = parts["fpi"].get(t)
        rows.append(f"""<tr><td class="rk">{i + 1}</td><td class="team">{logo(v, t)}{pos_tag(v, t)}<span class="nm">{esc(v['teams'][t]['name'])}</span></td>
<td>{rec(v, t)}</td><td class="num"><b>{v['ratings'][t]:+.1f}</b></td><td class="num">{'&ndash;' if sg is None else f'{sg:+.1f}'}</td>
<td class="num">{'&ndash;' if fp is None else f'{fp:+.1f}'}</td><td class="num">{parts['own'][t]:+.1f}</td>
<td class="num">{int(f['fpi_rank']) if f.get('fpi_rank') else '&ndash;'}</td><td class="num">{sim['avg_wins'][t]:.1f}</td>
<td class="num">{int(f['rem_sos_rank']) if f.get('rem_sos_rank') else '&ndash;'}</td></tr>""")
    return f"""<div class="title-row"><h2>Power ratings</h2></div>
<p class="note">Points better (+) or worse than an average team on a neutral field. Our rating averages Sagarin and ESPN FPI (each centered on the league average) with a fit to this season's scores that leans on those two early in the year. Home edge used: {v['home']:.1f} points. Sagarin through {esc(v['sag_date'] or 'n/a')}. Rest-of-season SOS rank is ESPN's (1 = hardest).</p>
<table class="power"><thead><tr><th>#</th><th class="l">Team</th><th>Rec</th><th>Rating</th><th>Sagarin</th><th>FPI</th><th>Season fit</th><th>FPI rank</th><th>Proj W</th><th>Rem SOS</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table>"""

# ---------- page shell ----------

CSS = """
:root { --bg:#ffffff; --panel:#f4f5f7; --border:#dde1e6; --text:#000; --muted:#5f6b7a; --accent:#b45309; }
:root[data-theme="dark"] { --bg:#0b0d10; --panel:#14171c; --border:#24282f; --text:#e8e8e8; --muted:#8a8f98; --accent:#f5c542; }
* { box-sizing:border-box; }
body { margin:0; padding:12px 20px 40px; background:var(--bg); color:var(--text); font-family:-apple-system,Segoe UI,Roboto,Arial,sans-serif; }
header { display:flex; align-items:center; justify-content:space-between; gap:8px; margin-bottom:10px; }
h1 { font-size:22px; margin:0; letter-spacing:.02em; } h1 span { color:var(--accent); }
h2 { font-size:18px; margin:0; } h3 { font-size:12px; letter-spacing:.06em; text-transform:uppercase; color:var(--muted); margin:0 0 6px; }
.meta { color:var(--muted); font-size:13px; margin-bottom:12px; }
.btn { background:var(--panel); color:var(--muted); border:1px solid var(--border); padding:3px 10px; border-radius:6px; font-size:14px; cursor:pointer; }
.page-nav { display:flex; gap:4px; margin-bottom:10px; border-bottom:1px solid var(--border); flex-wrap:wrap; }
.page-nav a { padding:6px 14px; font-size:14px; font-weight:600; color:var(--muted); text-decoration:none; border-bottom:2px solid transparent; margin-bottom:-1px; }
.page-nav a.active { color:var(--text); border-bottom-color:var(--accent); }
.title-row { display:flex; align-items:center; justify-content:space-between; gap:12px; flex-wrap:wrap; margin:8px 0 4px; }
.note { color:var(--muted); font-size:13px; margin:2px 0 12px; }
table { border-collapse:collapse; width:100%; font-size:14px; }
th { color:var(--muted); font-size:11.5px; text-transform:uppercase; letter-spacing:.04em; padding:4px 6px; border-bottom:2px solid var(--border); text-align:right; white-space:nowrap; }
th.l { text-align:left; }
td { padding:4px 6px; border-bottom:1px solid var(--border); text-align:right; white-space:nowrap; font-variant-numeric:tabular-nums; }
td.team { text-align:left; display:flex; align-items:center; gap:7px; font-weight:600; }
td.rk { font-weight:800; width:28px; }
.logo { width:20px; height:20px; object-fit:contain; flex:none; display:inline-block; }
.cf { color:var(--muted); font-weight:400; font-size:12px; }
tr.in-field td { background:rgba(245,197,66,.10); }
.mv { font-size:11px; font-weight:800; white-space:nowrap; } .mv.up { color:#16a34a; } .mv.down { color:#dc2626; }
.szn { font-size:10.5px; color:var(--muted); white-space:nowrap; font-weight:600; } .zero { color:var(--muted); opacity:.5; }
td.chg { text-align:center; padding-left:2px; padding-right:2px; }
.mtsel { background:var(--panel); color:var(--text); border:1px solid var(--border); border-radius:8px; padding:6px 10px; font-size:13.5px; width:240px; max-width:100%; }
.mtsel:focus { outline:none; border-color:var(--accent); }
.mthead { display:flex; align-items:center; gap:12px; margin:10px 0; } .mtname { font-size:20px; font-weight:800; display:flex; align-items:center; }
.trec { font-size:12px; font-weight:600; color:var(--muted); }
.mttiles { display:grid; grid-template-columns:repeat(7,1fr); gap:10px; margin:0 0 12px; } @media (max-width:900px) { .mttiles { grid-template-columns:repeat(3,1fr); } }
.mttile { background:var(--panel); border:1px solid var(--border); border-radius:10px; padding:8px 10px; } .mtv { font-size:20px; font-weight:800; } .mtl { color:var(--muted); font-size:11.5px; text-transform:uppercase; letter-spacing:.04em; }
.mtgame { background:var(--panel); border:1px solid var(--border); border-radius:10px; padding:8px 12px; display:flex; align-items:center; gap:6px; flex-wrap:wrap; font-size:14px; }
.mtlist { display:flex; flex-direction:column; gap:8px; }
.mtrow { background:var(--panel); border:1px solid var(--border); border-radius:10px; padding:8px 12px; display:grid; grid-template-columns:minmax(0,1.6fr) 150px minmax(0,1.6fr); gap:10px; align-items:center; font-size:13px; }
.mtrow.own { border-left:4px solid var(--accent); } .mtrow.live-row { border-color:#16a34a; } .mtrow.noise { opacity:.6; }
.mtm, .mtroot { display:flex; align-items:center; gap:4px; flex-wrap:wrap; } .mtouts { display:flex; flex-direction:column; gap:2px; font-variant-numeric:tabular-nums; }
.mto .up { color:#16a34a; font-weight:700; } .mto .down { color:#dc2626; } .quiet { color:var(--muted); }
.mtsched { border-collapse:collapse; font-size:13px; min-width:420px; } .mtsched td, .mtsched th { padding:4px 10px; border-bottom:1px solid var(--border); }
.mtsched th { color:var(--muted); font-size:11.5px; text-transform:uppercase; } .mtsched .l { text-align:left; } .mtsched tr.done td { color:var(--muted); }
.mtsched .wc { padding:1px 6px; border-radius:4px; }
.mtsched td .logo { vertical-align:middle; margin:0 4px; }
.up { color:#16a34a; font-weight:700; } .down { color:#dc2626; font-weight:700; }
td.espn { color:var(--muted); }
.two { display:grid; grid-template-columns:1fr; gap:18px; } .conf-h { margin-top:14px; font-size:14px; color:var(--text); }
.strip { display:inline-flex; gap:2px; } .sc { width:18px; height:18px; border-radius:3px; border:1px solid var(--border); font-size:10px; font-weight:700; display:inline-flex; align-items:center; justify-content:center; }
.prk { display:inline-flex; align-items:center; justify-content:center; min-width:24px; padding:0 4px; height:16px; border-radius:4px; background:var(--accent); color:#000; font-weight:800; font-size:10.5px; margin-right:4px; flex:none; }
.ggrid { display:grid; grid-template-columns:repeat(3,1fr); gap:14px; }
@media (max-width:1250px) { .ggrid { grid-template-columns:repeat(2,1fr); } } @media (max-width:800px) { .ggrid { grid-template-columns:1fr; } }
.gcard { background:var(--panel); border:1px solid var(--border); border-radius:10px; padding:10px 12px; }
.gcard.live-card { border:2px solid #16a34a; box-shadow:0 0 0 1px rgba(22,163,74,.35); }
.imp { border-radius:4px; padding:0 6px; font-weight:800; font-size:12px; white-space:nowrap; }
.t-brnz { background:#8c4a22; color:#fff; } .t-silv { background:#c9ced6; color:#111; }
.t-gold { background:#ffc928; color:#000; }
.t-plat { background:linear-gradient(135deg,#f2fdff,#7fd8ff); color:#002a3a; box-shadow:0 0 6px rgba(127,216,255,.8); }
.gtop { display:flex; gap:10px; font-size:12px; color:var(--muted); font-weight:600; align-items:center; } .gtop .spread { margin-left:auto; }
.dtag { font-size:10.5px; border:1px solid var(--border); border-radius:4px; padding:0 5px; }
.gteams { display:flex; align-items:center; justify-content:space-between; gap:6px; font-weight:700; font-size:15px; margin:8px 0 6px; }
.gteams span { display:flex; align-items:center; gap:6px; } .score { font-size:18px; }
.gteams .tn { display:flex; flex-direction:column; align-items:flex-start; gap:0; line-height:1.15; }
.gteams .home .tn { align-items:flex-end; } .gteams .tline { gap:0; }
.trec { font-size:11px; font-weight:600; color:var(--muted); }
.wpbar { display:flex; height:7px; border-radius:4px; overflow:hidden; }
.wplab { display:flex; justify-content:space-between; font-size:11px; color:var(--muted); margin:2px 0 8px; }
.delta { display:grid; grid-template-columns:18px 1fr 58px 104px 104px; align-items:center; gap:6px; font-size:13px; padding:2px 0; }
.delta .nm, .fmove .nm { font-weight:600; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; display:flex; align-items:center; }
.delta .now { color:var(--muted); font-size:12px; text-align:right; }
.delta.noise { opacity:.38; }
.delta.kicked { grid-template-columns:18px 1fr 80px 96px 96px; } .delta.kicked .now { white-space:nowrap; } .khead { font-size:11px; color:var(--muted); padding:0 0 2px 24px; }
.delta .kick, .fmove .kick { color:var(--muted); font-size:12px; text-align:right; }
.fmove.noise { opacity:.38; }
.fmove { display:grid; grid-template-columns:18px 1fr 44px 14px 44px 36px 64px; align-items:center; gap:6px; font-size:13px; padding:2px 0; }
.fmove .now { text-align:right; font-weight:600; } .fmove .arr { color:var(--muted); text-align:center; } .fmove .up, .fmove .down { text-align:right; }
.delta .out { font-size:12px; text-align:right; font-variant-numeric:tabular-nums; }
.quiet { color:var(--muted); font-size:12.5px; font-style:italic; }
.live { color:#ef4444; display:inline-flex; align-items:center; gap:5px; }
.blip { width:8px; height:8px; border-radius:50%; background:#ef4444; animation:pulse 1.6s infinite; }
@keyframes pulse { 0% { box-shadow:0 0 0 0 rgba(239,68,68,.55);} 70% { box-shadow:0 0 0 7px rgba(239,68,68,0);} 100% { box-shadow:0 0 0 0 rgba(239,68,68,0);} }
.lop-h { margin-top:26px; } table.lop { max-width:860px; } table.lop td.l { text-align:left; color:var(--muted); } table.lop td.c, table.ctab td.c { text-align:center; color:var(--muted); }
.bracket { display:grid; grid-template-columns:1fr 1fr; gap:22px 30px; } @media (max-width:1000px) { .bracket { grid-template-columns:1fr; } }
.bconf { background:var(--panel); border:1px solid var(--border); border-radius:10px; padding:10px 12px; }
.bconf > h3 { font-size:15px; color:var(--text); }
.lbl { font-size:11px; letter-spacing:.06em; text-transform:uppercase; color:var(--muted); margin:8px 0 2px; }
.bbox { display:flex; align-items:center; gap:7px; height:34px; padding:0 9px; border-radius:7px; margin:3px 0; font-weight:700; font-size:14px; overflow:hidden; white-space:nowrap; }
.bbox .seed { display:inline-flex; align-items:center; justify-content:center; width:20px; height:20px; border-radius:50%; background:rgba(255,255,255,.35); font-size:12px; flex:none; }
.bbox .bn { flex:1; overflow:hidden; text-overflow:ellipsis; } .bbox .bp { font-size:12px; opacity:.9; }
.bbox .logo { background:#fff; border-radius:50%; padding:2px; }
.sub-h { margin-top:16px; }
.chip { display:inline-flex; align-items:center; gap:6px; background:var(--bg); border:1px solid var(--border); border-radius:999px; padding:4px 10px; margin:0 6px 6px 0; font-size:13px; font-weight:600; }
table.ctab { font-size:13px; } table.ctab td.team { font-weight:600; }
table.power { max-width:1000px; }
.seg { display:inline-flex; border:1px solid var(--border); border-radius:8px; overflow:hidden; }
.seg a { padding:5px 12px; font-size:13px; font-weight:600; color:var(--muted); text-decoration:none; }
.seg a.on { background:var(--accent); color:#000; }
.tsearch { display:flex; align-items:center; gap:8px; flex:1; justify-content:flex-end; }
.tsearch input { background:var(--panel); color:var(--text); border:1px solid var(--border); border-radius:8px; padding:6px 10px; font-size:13.5px; width:240px; max-width:100%; }
.tsearch input:focus { outline:none; border-color:var(--accent); }
.tsmsg { color:var(--muted); font-size:12px; white-space:nowrap; } .tsnone { margin:6px 0 12px; }
.gcard.found { border-color:var(--accent); box-shadow:0 0 0 1px var(--accent); }
.divgrid { display:grid; grid-template-columns:minmax(0,1150px); gap:6px 30px; } @media (min-width:1900px) { .divgrid { grid-template-columns:1fr 1fr; grid-template-rows:repeat(4,auto); grid-auto-flow:column; } }
.dpanel .conf-h { margin-top:14px; }
table.stand { table-layout:fixed; } table.stand th:first-child { width:4%; } table.stand th:nth-child(2) { width:18%; }
table.stand th:nth-child(n+3):nth-child(-n+5) { width:4%; } table.stand th:nth-child(n+14) { width:8%; }
table.stand td { padding:6px 8px; } th.sep-l, td.sep-l { border-left:2px solid var(--border); }
footer { margin-top:30px; color:var(--muted); font-size:12px; }
@media (max-width:700px) { body { padding:10px 16px 30px; } table.odds, table.power, table.stand { display:block; overflow-x:auto; } }
"""

PAGE = """<!doctype html>
<html><head><meta charset="utf-8"><title>NFL '26 Predictor</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>{css}</style></head>
<body>
<header><h1>NFL <span>'26</span> Predictor</h1><button class="btn" id="theme-toggle"></button></header>
<nav class="page-nav">
  <a href="/" class="{a_stand}">Standings</a><a href="/power" class="{a_power}">Power Ratings</a><a href="/bracket" class="{a_bracket}">Bracket</a>
  <a href="/odds" class="{a_odds}">Playoff Odds</a><a href="/week" class="{a_week}">This Week</a>
</nav>
<div class="meta">{meta} &middot; simulations run {updated} &middot; ESPN checked {checked} &middot; refreshing in <span id="countdown">{refresh}s</span> {error}</div>
{body}
<footer>Data: ESPN (scores, lines, FPI), Sagarin ratings. Tiebreakers: the NFL's official procedure (points-based steps skipped in simulated seasons). Rough in-house estimates, not official.</footer>
<script>
function applyTheme(t) {{ document.documentElement.setAttribute('data-theme', t);
  document.getElementById('theme-toggle').textContent = t === 'dark' ? 'Light' : 'Dark';
  try {{ localStorage.setItem('nflPredTheme', t); }} catch (e) {{}} }}
document.getElementById('theme-toggle').addEventListener('click', function() {{
  applyTheme((document.documentElement.getAttribute('data-theme') || 'light') === 'dark' ? 'light' : 'dark'); }});
var saved = null; try {{ saved = localStorage.getItem('nflPredTheme'); }} catch (e) {{}}
applyTheme(saved || 'dark');
(function() {{ var R = {refresh}; var el = document.getElementById('countdown'); var K = 'refreshAt';
  // one refresh time per app, kept in the browser, so changing tabs doesn't restart the count
  var at = 0; try {{ at = +localStorage.getItem(K) || 0; }} catch (e) {{}}
  var now = Date.now(); if (at <= now || at > now + R * 1000) {{ at = now + R * 1000; try {{ localStorage.setItem(K, at); }} catch (e) {{}} }}
  function tick() {{ var s = Math.max(0, Math.ceil((at - Date.now()) / 1000)); if (el) el.textContent = s + 's';
    if (s === 0) {{ try {{ localStorage.setItem(K, Date.now() + R * 1000); }} catch (e) {{}} location.reload(); }} }}
  tick(); setInterval(tick, 1000); }})();
</script></body></html>"""


def render_page(active, fn, **kw):
    v, updated, error, checked = state.snapshot()
    err = f'&middot; <span style="color:#dc2626">last update error: {esc(error)}</span>' if error else ""
    if v is None:
        body = '<p class="note">Loading the season and running the first simulations&hellip; (about 30 seconds)</p>'
        meta = "2026 season"
    else:
        body = fn(v, **kw)
        meta = f"{v['season']} season &middot; Week {v['week']} &middot; {v['sim']['n']:,} simulations"
    t = lambda d: d.strftime("%I:%M:%S %p").lstrip("0") if d else "&ndash;"
    return PAGE.format(css=CSS, body=body, meta=meta, error=err, refresh=PAGE_REFRESH, updated=t(updated), checked=t(checked),
                       **{f"a_{k}": ("active" if active == k else "") for k in ("stand", "odds", "week", "bracket", "power")})


ROUTES = {"/track": ("track", render_trackrecord), "/myteam": ("myteam", render_myteam), "/": ("stand", render_standings), "/power": ("power", render_power), "/bracket": ("bracket", render_bracket),
          "/odds": ("odds", render_odds), "/week": ("week", render_week)}


def ratings_json():
    """Read-only for other local apps (Best Bets): blended Sagarin + FPI +
    results ratings in points, home edge, game SD, and team info for matching."""
    v, updated, error, checked = state.snapshot()
    if v is None:
        return {"ready": False}
    sim, teams = v["sim"], v.get("teams", {})
    return {"ready": True, "updated": updated.isoformat() if updated else None, "ratings": v["ratings"],
            "home": v["home"], "sd": S.MARGIN_SD, "teams": teams,
            "checked": checked.isoformat() if checked else None, "error": error,
            "odds": {teams[t]["abbr"]: [round(sim["make"][t], 2), round(sim["div"][t], 2), round(sim["top"][t], 2)]
                     for t in teams if t in sim["make"]}}


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        url = urlparse(self.path)
        if url.path == "/api/ratings.json":
            body = json.dumps(ratings_json(), default=str).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if url.path not in ROUTES:
            self.send_response(404)
            self.end_headers()
            return
        kw = {}
        if url.path == "/myteam":
            kw["team"] = (parse_qs(url.query).get("team") or [None])[0]
        if url.path == "/week":
            kw["sort"] = "time" if parse_qs(url.query).get("sort") == ["time"] else "importance"
        if url.path == "/":
            kw["mode"] = "projected" if parse_qs(url.query).get("mode") == ["projected"] else "today"
        try:
            body = render_page(*ROUTES[url.path], **kw).encode("utf-8")
        except Exception:
            traceback.print_exc()
            self.send_response(500)
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, fmt, *args):
        pass


def main():
    threading.Thread(target=poll_loop, daemon=True).start()
    server = ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    url = f"http://127.0.0.1:{PORT}/"
    print(f"NFL '26 predictor at {url}")
    try:
        webbrowser.open(url)
    except Exception:
        pass
    server.serve_forever()


if __name__ == "__main__":
    main()
