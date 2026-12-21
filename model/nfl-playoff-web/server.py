"""NFL playoff picture: standings, scores, playoff picture + this week's
scenarios, and a clinch board with the bracket.

Run: python server.py  (serves http://127.0.0.1:8938/)
Stdlib only; the math lives in nfl_engine.py.
"""

import html
import threading
import time
import traceback
import webbrowser
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

import nfl_engine as E

PORT = 8938
POLL_SECONDS = 60
PAGE_REFRESH_SECONDS = 60
FULL_SCHEDULE_REFRESH_SECONDS = 30 * 60
PREDICTOR_REFRESH_SECONDS = 30 * 60
MAX_TICKER_EVENTS = 30

TARGET_ORDER = ["top_seed", "division", "playoffs"]  # strongest clinch first


def esc(s):
    return html.escape(str(s), quote=True)


# ------------------------------------------------------------- colors ----

def brightness(hex_color):
    r, g, b = int(hex_color[1:3], 16), int(hex_color[3:5], 16), int(hex_color[5:7], 16)
    return (r * 299 + g * 587 + b * 114) // 1000


def lighten_to(hex_color, target):
    cur = brightness(hex_color)
    if cur >= target:
        return hex_color
    r, g, b = int(hex_color[1:3], 16), int(hex_color[3:5], 16), int(hex_color[5:7], 16)
    f = (target - cur) / (255 - cur)
    return "#{:02x}{:02x}{:02x}".format(round(r + (255 - r) * f), round(g + (255 - g) * f), round(b + (255 - b) * f))


def text_on(hex_color):
    return "#000000" if brightness(hex_color) > 150 else "#ffffff"


def color_distance(a, b):
    return sum(abs(int(a[i:i + 2], 16) - int(b[i:i + 2], 16)) for i in (1, 3, 5))


def team_color_css(teams):
    """--team-<id> per team: primary color in light mode, a lightened
    version in dark mode so colored names stay readable."""
    light = "; ".join(f"--team-{tid}: {t['color']}" for tid, t in sorted(teams.items()))
    dark = "; ".join(
        f"--team-{tid}: {lighten_to(max((t['color'], t['alt']), key=brightness) if brightness(t['alt']) < 235 else t['color'], 150)}"
        for tid, t in sorted(teams.items())
    )
    return f"  :root {{ {light}; }}\n  :root[data-theme=\"dark\"] {{ {dark}; }}"


# --------------------------------------------------------------- data ----

class Store:
    """Everything fetched from ESPN, refreshed by the poll loop."""

    def __init__(self):
        self.teams = None
        self.season = None
        self.week = None
        self.weeks = {}  # week -> [games]
        self.weeks_fetched_at = 0
        self.predictor = {}  # game id -> (fetched_at, (pH, pA, pT) or None)
        self.live = {}  # game id -> {"wp": (pH, pA, pT), "timeline": [(elapsed_s, home_pct)]}

    def refresh(self):
        if self.teams is None:
            self.teams = E.fetch_teams()
        season, stype, week = E.fetch_current_week()
        if stype == 1:
            week = 1
        elif stype == 3 or stype == 4:
            week = E.SEASON_WEEKS
        self.season, self.week = season, week
        now = time.time()
        if not self.weeks or now - self.weeks_fetched_at > FULL_SCHEDULE_REFRESH_SECONDS:
            for w in range(1, E.SEASON_WEEKS + 1):
                self.weeks[w] = E.fetch_week(season, w)
            self.weeks_fetched_at = now
        else:
            self.weeks[week] = E.fetch_week(season, week)
        self._refresh_probabilities()

    def games(self):
        return [g for w in sorted(self.weeks) for g in self.weeks[w]]

    def _refresh_probabilities(self):
        now = time.time()
        live_ids = set()
        for g in self.weeks.get(self.week, []):
            if g["state"] == "in":
                live_ids.add(g["id"])
                try:
                    self.live[g["id"]] = parse_live_probability(E.fetch_summary(g["id"]))
                except Exception:
                    pass
            elif g["state"] == "pre":
                cached = self.predictor.get(g["id"])
                if cached is None or now - cached[0] > PREDICTOR_REFRESH_SECONDS:
                    try:
                        self.predictor[g["id"]] = (now, parse_predictor(E.fetch_summary(g["id"])))
                    except Exception:
                        self.predictor[g["id"]] = (now, None)
        for gid in list(self.live):
            if gid not in live_ids:
                del self.live[gid]


def parse_predictor(summary):
    """ESPN's pregame Matchup Predictor -> (pHome, pAway, pTie)."""
    pred = summary.get("predictor") or {}
    try:
        h = float(pred["homeTeam"]["gameProjection"]) / 100
        a = float(pred["awayTeam"]["gameProjection"]) / 100
    except (KeyError, TypeError, ValueError):
        return None
    return (h, a, max(0.0, 1 - h - a))


def _clock_seconds(text):
    try:
        mm, ss = text.split(":")
        return int(mm) * 60 + int(ss)
    except (AttributeError, ValueError):
        return 0


def parse_live_probability(summary):
    """Current win probability and the play-by-play timeline, with each play
    placed on the game clock (60 minutes, overtime after)."""
    wp = summary.get("winprobability") or []
    plays = {}
    drives = summary.get("drives") or {}
    for d in (drives.get("previous") or []) + ([drives["current"]] if drives.get("current") else []):
        for p in d.get("plays") or []:
            period = (p.get("period") or {}).get("number") or 1
            clock = _clock_seconds((p.get("clock") or {}).get("displayValue"))
            if period <= 4:
                elapsed = (period - 1) * 900 + (900 - clock)
            else:
                elapsed = 3600 + (period - 5) * 600 + (600 - clock)
            plays[p.get("id")] = elapsed
    timeline = []
    last = None
    for entry in wp:
        pct = entry.get("homeWinPercentage")
        if pct is None:
            continue
        tie = entry.get("tiePercentage") or 0.0
        last = (pct, max(0.0, 1 - pct - tie), tie)
        elapsed = plays.get(entry.get("playId"))
        if elapsed is not None:
            timeline.append((elapsed, pct * 100))
    timeline.sort()
    return {"wp": last, "timeline": timeline}


# ------------------------------------------------------------ compute ----

class Cache:
    def __init__(self):
        self.lock = threading.Lock()
        self.data = None
        self.error = None
        self.updated = None
        self.events = []
        self._prev_marks = None

    def store(self, data, error):
        with self.lock:
            if data is not None:
                self._record_events(data)
                self.data = data
                self.updated = datetime.now().strftime("%I:%M:%S %p").lstrip("0")
            self.error = error

    def snapshot(self):
        with self.lock:
            return self.data, self.updated or "-", self.error

    def _record_events(self, data):
        marks = {tid: row["top_mark"] for tid, row in data["rows"].items()}
        if self._prev_marks is not None:
            for tid, mark in marks.items():
                prev = self._prev_marks.get(tid)
                if mark and mark != prev:
                    text = {"z": "clinched the No. 1 seed", "y": "clinched the division",
                            "x": "clinched a playoff berth", "e": "eliminated from playoff contention"}[mark]
                    self.events.insert(0, {
                        "tid": tid, "nick": data["teams"][tid]["nick"], "text": text,
                        "kind": "eliminated" if mark == "e" else "clinch",
                        "time": datetime.now().strftime("%a %I:%M %p").replace(" 0", " "),
                    })
            del self.events[MAX_TICKER_EVENTS:]
        self._prev_marks = marks


store = Store()
cache = Cache()
_scenario_memory = {"key": None, "items": [], "order": [], "per_team": {}, "pending": set()}


def game_probs(g):
    """(pHome, pAway, pTie) for pricing scenarios; decided games are certain."""
    if g["outcome"] is not None:
        return {"H": (1.0, 0.0, 0.0), "A": (0.0, 1.0, 0.0), "T": (0.0, 0.0, 1.0)}[g["outcome"]], "final"
    live = store.live.get(g["id"])
    if live and live["wp"]:
        return live["wp"], "live"
    pred = (store.predictor.get(g["id"]) or (0, None))[1]
    if pred:
        return pred, "pregame"
    return (0.5, 0.5, 0.0), "none"


def streak(teams, games, tid):
    done = sorted((g for g in games if g["outcome"] is not None and tid in (g["home"], g["away"])),
                  key=lambda g: g["date"])
    if not done:
        return "-"
    letters = []
    for g in done:
        side = "H" if g["home"] == tid else "A"
        letters.append("T" if g["outcome"] == "T" else "W" if g["outcome"] == side else "L")
    last = letters[-1]
    n = 0
    for c in reversed(letters):
        if c != last:
            break
        n += 1
    return f"{last}{n}"


def next_game(teams, games, tid):
    upcoming = sorted((g for g in games if g["outcome"] is None and tid in (g["home"], g["away"])),
                      key=lambda g: g["date"])
    if not upcoming:
        return "-"
    g = upcoming[0]
    if g["home"] == tid:
        return f"vs {teams[g['away']]['abbr']}"
    return f"@ {teams[g['home']]['abbr']}"


def compute():
    store.refresh()
    return build_data(store.teams, store.games(), store.season, store.week)


def build_data(teams, games, season, week):
    outcomes = {g["id"]: g["outcome"] for g in games if g["outcome"] is not None}
    scores = {g["id"]: (g["home_score"], g["away_score"]) for g in games if g["completed"]}

    recs = E.Records(teams, games, outcomes, scores)
    tb = E.Tiebreaker(recs, full_info=True)
    snapshots = {}
    for conf in E.CONFERENCES:
        _, snapshots[conf] = E.seed_conference(tb, conf)

    state = E.build_state(teams, games)
    statuses = {t: E.team_status(state, t) for t in teams}
    E.settle_divisions(teams, games, state, statuses)
    E.settle_playoffs(teams, games, state, statuses)
    exact_used = {}
    tables = {}
    for conf in E.CONFERENCES:
        relevant = E.relevant_teams(state, conf, statuses)
        table = E.exact_table(teams, games, conf, relevant) if relevant else None
        tables[conf] = (table, relevant)
        exact_used[conf] = table is not None
        if table is None:
            continue
        seen = {t: set() for t in relevant}
        for _, seeds in table[1]:
            for t, s in seeds.items():
                seen[t] |= s
        for t in teams:
            if teams[t]["conf"] != conf:
                continue
            st = statuses[t]
            ex = seen.get(t, {99})
            playoff = sorted(x for x in ex if x <= E.PLAYOFF_SEEDS)
            st["seeds"] = playoff
            st["can_miss"] = any(x > E.PLAYOFF_SEEDS for x in ex)
            st["clinched_playoffs"] = bool(playoff) and not st["can_miss"]
            st["eliminated"] = not playoff
            st["clinched_top_seed"] = ex == {1}
            st["clinched_division"] = bool(ex) and max(ex) <= E.DIVISION_SEEDS
            st["eliminated_division"] = not any(x <= E.DIVISION_SEEDS for x in ex)

    rows = {}
    for tid, info in teams.items():
        st = statuses[tid]
        marks = []
        if st["clinched_top_seed"]:
            marks.append("z")
        if st["clinched_division"]:
            marks.append("y")
        if st["clinched_playoffs"]:
            marks.append("x")
        if st["eliminated"]:
            marks.append("e")
        w, l, t = recs.wlt(tid)
        dw, dl, dt = recs.wlt(tid, lambda o, tid=tid: recs.same_div(tid, o))
        cw, cl, ct = recs.wlt(tid, lambda o, tid=tid: recs.same_conf(tid, o))
        pfpa = recs.pf_pa(tid) or (0, 0)
        rows[tid] = {
            "tid": tid, "w": w, "l": l, "t": t, "pct": recs.pct(tid),
            "div_rec": fmt_rec(dw, dl, dt), "conf_rec": fmt_rec(cw, cl, ct),
            "pf": pfpa[0], "pa": pfpa[1], "diff": pfpa[0] - pfpa[1],
            "streak": streak(teams, games, tid), "next": next_game(teams, games, tid),
            "marks": marks, "top_mark": marks[0] if marks else None,
            "seeds": st["seeds"], "can_miss": st["can_miss"],
        }

    scenarios = compute_scenarios(teams, games, state, tables, season, week)
    return {
        "teams": teams, "games": games, "week": week, "season": season,
        "rows": rows, "snapshots": snapshots, "scenarios": scenarios, "exact_used": exact_used,
    }


def fmt_rec(w, l, t):
    return f"{w}-{l}-{t}" if t else f"{w}-{l}"


def compute_scenarios(teams, games, state, tables, season, week):
    """This week's scenarios, worked out once per week and then held, so a
    scenario stays up with its conditions checked off as games finish."""
    key = (season, week)
    # A (team, target) whose scenario threw is remembered in "pending" and
    # retried on every poll until it works, instead of being frozen as
    # "no scenario" for the rest of the week (same lesson as mlb-playoff-web's
    # 2026-09-25 "don't freeze from a bad poll" fix). Scenarios that worked
    # stay frozen as before; only the failed ones are recomputed.
    def attempt(x, target, relevant, table):
        try:
            sc = E.week_scenario(teams, games, week, x, target, relevant, table)
        except Exception:
            traceback.print_exc()
            return False
        if sc and sc["cases"]:
            _scenario_memory["per_team"][x][target] = sc
        return True

    changed = False
    if _scenario_memory["key"] != key:
        _scenario_memory.update(key=key, order=[], per_team={}, pending=set())
        for conf in E.CONFERENCES:
            table, relevant = tables[conf]
            for x in sorted(relevant, key=lambda t: -state.points[t]):
                _scenario_memory["order"].append(x)
                _scenario_memory["per_team"][x] = {}
                for target in E.TARGETS:
                    if not attempt(x, target, relevant, table):
                        _scenario_memory["pending"].add((conf, x, target))
        changed = True
    elif _scenario_memory["pending"]:
        for conf, x, target in sorted(_scenario_memory["pending"]):
            table, relevant = tables[conf]
            if attempt(x, target, relevant, table):
                _scenario_memory["pending"].discard((conf, x, target))
        changed = True
    if changed:
        if _scenario_memory["pending"]:
            print(f"[scenarios] week {week}: {len(_scenario_memory['pending'])} scenario(s) failed - retrying next poll", flush=True)
        items = []
        for x in _scenario_memory["order"]:
            items.extend(merge_targets(x, _scenario_memory["per_team"][x]))
        _scenario_memory["items"] = items
    by_id = {g["id"]: g for g in games}
    rendered = []
    for item in _scenario_memory["items"]:
        probs = {}
        sources = set()
        for gid in item["games"]:
            p, src = game_probs(by_id[gid])
            probs[gid] = p
            sources.add(src)
        chance = E.scenario_probability(item["games"], item["success"], probs)
        rendered.append({**item, "chance": chance,
                         "chance_est": bool(sources & {"pregame", "none"})})
    return rendered


def merge_targets(x, per_target):
    """One box per team and direction: a clinch whose conditions are exactly
    those of a stronger clinch (e.g. the division when the division also
    means the No. 1 seed) is folded into the stronger one's label."""
    out = []
    clinch_keys = [k for k in TARGET_ORDER if k in per_target]
    used = set()
    for i, k in enumerate(clinch_keys):
        if k in used:
            continue
        labels = [E.TARGETS[k][0]]
        for weaker in clinch_keys[i + 1:]:
            if weaker not in used and _same_cases(per_target[k], per_target[weaker]):
                labels.append(E.TARGETS[weaker][0].lower())
                used.add(weaker)
        sc = per_target[k]
        # Drop cases that already clinch a stronger target listed above
        # (e.g. a berth case that is just the division-title case) and
        # point back to that box instead of repeating it.
        stronger = [s for s in clinch_keys[:i] if s not in used]
        kept, covered_by = [], []
        for case in sc["cases"]:
            hit = next((s for s in stronger if any(_case_implies(sc, case, per_target[s], sc2)
                                                   for sc2 in per_target[s]["cases"])), None)
            if hit is None:
                kept.append(case)
            elif hit not in covered_by:
                covered_by.append(hit)
        if covered_by and kept:
            sc = {**sc, "cases": kept, "also_via": [E.TARGETS[s][0] for s in covered_by]}
        out.append({"team": x, "target": k, "is_clinch": True, "label": labels[0] + (
            " (and " + ", ".join(labels[1:]) + ")" if len(labels) > 1 else ""), **sc})
    if "eliminated" in per_target:
        out.append({"team": x, "target": "eliminated", "is_clinch": False,
                    "label": E.TARGETS["eliminated"][0], **per_target["eliminated"]})
    return out


def _case_implies(sc_a, case_a, sc_b, case_b):
    """True when every result set meeting case_a also meets case_b."""
    a = {sc_a["games"][i]: set(c) for i, c in case_a.items()}
    return all(sc_b["games"][j] in a and a[sc_b["games"][j]] <= set(c) for j, c in case_b.items())


def _same_cases(a, b):
    def norm(sc):
        return sorted(sorted((sc["games"][i], "".join(sorted(c))) for i, c in case.items()) for case in sc["cases"])
    return norm(a) == norm(b)


def poll_loop():
    while True:
        try:
            cache.store(compute(), None)
        except Exception as exc:
            traceback.print_exc()
            cache.store(None, f"{type(exc).__name__}: {exc}")
        time.sleep(POLL_SECONDS)


# ------------------------------------------------------------ helpers ----

def dot(tid):
    return f'<span class="dot" style="background:var(--team-{tid})"></span>'


def colored(tid, teams):
    return f'<strong style="color:var(--team-{tid})">{esc(teams[tid]["nick"])}</strong>'


def pct_str(p):
    s = f"{p:.3f}"
    return s[1:] if s.startswith("0") else s


def kickoff_local(iso):
    try:
        dt = datetime.strptime(iso, "%Y-%m-%dT%H:%MZ").replace(tzinfo=timezone.utc).astimezone()
    except ValueError:
        return iso
    return dt.strftime("%a %I:%M %p").replace(" 0", " ")


# -------------------------------------------------------- standings page ----

def render_standings(data):
    teams, rows = data["teams"], data["rows"]
    panels = []
    for conf in E.CONFERENCES:
        snap = data["snapshots"][conf]
        tables = []
        for div in sorted(d for d in E.DIVISIONS if d.startswith(conf)):
            order = snap["division_orders"][div]
            body = "".join(standings_row(rows[t], teams) for t in order)
            tables.append(f"""
            <table class="standings">
              <colgroup><col style="width:24%"><col style="width:5%"><col style="width:5%"><col style="width:4%"><col style="width:7%"><col style="width:7%"><col style="width:8%"><col style="width:6%"><col style="width:6%"><col style="width:7%"><col style="width:6%"><col style="width:9%"></colgroup>
              <tr><th class="label">{esc(div)}</th><th>W</th><th>L</th><th>T</th><th>PCT</th><th>DIV</th><th>CONF</th><th>PF</th><th>PA</th><th>DIFF</th><th>STRK</th><th>NEXT</th></tr>
              {body}
            </table>""")
        race = render_race(conf, data)
        panels.append(f'<div class="league-panel"><h2>{"American" if conf == "AFC" else "National"} Football Conference</h2>{"".join(tables)}{race}</div>')
    return f"""<div class="leagues">{''.join(panels)}</div>
<div class="legend">z - clinched No. 1 seed &amp; bye &nbsp; y - clinched division &nbsp; x - clinched playoff berth &nbsp; e - eliminated</div>"""


def standings_row(r, teams):
    t = teams[r["tid"]]
    mark = f' - {r["top_mark"]}' if r["top_mark"] else ""
    diff = f'+{r["diff"]}' if r["diff"] > 0 else str(r["diff"])
    return f"""<tr>
      <td class="team-cell">{dot(r['tid'])}{esc(t['nick'])}<span class="marker">{esc(mark)}</span></td>
      <td>{r['w']}</td><td>{r['l']}</td><td>{r['t']}</td><td>{pct_str(r['pct'])}</td>
      <td>{r['div_rec']}</td><td>{r['conf_rec']}</td><td>{r['pf']}</td><td>{r['pa']}</td><td>{diff}</td>
      <td>{r['streak']}</td><td class="next-cell">{esc(r['next'])}</td></tr>"""


def render_race(conf, data):
    teams, rows = data["teams"], data["rows"]
    snap = data["snapshots"][conf]
    seeds = snap["seeds"]
    hunt = [t for t in snap["pool_order"] if t not in seeds]
    body = []
    for i, t in enumerate(seeds + hunt):
        r = rows[t]
        kind = "DIV" if i < E.DIVISION_SEEDS else ("WC" if i < E.PLAYOFF_SEEDS else "")
        seed = str(i + 1) if i < E.PLAYOFF_SEEDS else ""
        cls = ' class="cutoff-line"' if i == E.PLAYOFF_SEEDS - 1 else ""
        mark = f' - {r["top_mark"]}' if r["top_mark"] else ""
        body.append(f"""<tr{cls}><td>{seed}</td><td class="team-cell">{dot(t)}{esc(teams[t]['nick'])}<span class="marker">{esc(mark)}</span></td>
          <td>{fmt_rec(r['w'], r['l'], r['t'])}</td><td>{pct_str(r['pct'])}</td><td>{r['conf_rec']}</td><td class="next-cell">{kind}</td></tr>""")
    return f"""<div class="wc-block"><h3>{conf} Playoff Race</h3>
      <table class="standings"><colgroup><col style="width:7%"><col style="width:38%"><col><col><col><col style="width:10%"></colgroup>
      <tr><th>#</th><th class="label">If the season ended today</th><th>W-L-T</th><th>PCT</th><th>CONF</th><th></th></tr>
      {''.join(body)}</table></div>"""


# ----------------------------------------------------------- scores page ----

def render_wp_bar(g, teams, probs, source):
    ph, pa, pt = probs
    home_pct = round(ph * 100, 1)
    away_pct = round(pa * 100, 1)
    label = {"live": "Win prob", "pregame": "ESPN matchup predictor"}.get(source)
    if label is None:
        return ""
    title = "ESPN live win probability" if source == "live" else "ESPN pregame matchup predictor"
    away_c = teams[g["away"]]["color"]
    home_c = teams[g["home"]]["color"]
    if color_distance(away_c, home_c) < 90:
        away_c = teams[g["away"]]["alt"]
    tie_txt = f' <span class="wp-tie">tie {pt * 100:.1f}%</span>' if pt >= 0.001 else ""
    return f"""
      <div class="wp-block" title="{esc(title)}">
        <div class="wp-label">{label}{tie_txt}</div>
        <div class="wp-row">
          <span class="wp-pct">{away_pct:.1f}%</span>
          <div class="wp-track">
            <div class="wp-fill" style="flex:{away_pct} 1 0;background:{away_c}"></div>
            <div class="wp-fill" style="flex:{home_pct} 1 0;background:{home_c}"></div>
          </div>
          <span class="wp-pct">{home_pct:.1f}%</span>
        </div>
      </div>"""


def render_wp_chart(points, away_abbr, home_abbr, away_c, home_c, uid):
    """Home team's win chance over the game: home above the 50% line, away
    below, the gap filled in the leading team's color. x is the game clock
    (four 15-minute quarters, overtime extends it)."""
    if not points:
        return ""
    w, h = 260, 66
    left, right, top, bottom = 26, 4, 4, 4
    pw, ph = w - left - right, h - top - bottom
    mid = top + ph / 2
    span = max(3600, points[-1][0])

    def x(sec):
        return left + sec / span * pw

    def y(pct):
        return top + (100 - pct) / 100 * ph

    coords = [(left, mid)] + [(x(s), y(p)) for s, p in points]
    line = " ".join(f"{a:.1f},{b:.1f}" for a, b in coords)
    area = line + f" {coords[-1][0]:.1f},{mid:.1f} {left:.1f},{mid:.1f}"
    ticks = "".join(
        f'<line x1="{x(q * 900):.1f}" y1="{top}" x2="{x(q * 900):.1f}" y2="{top + ph}" class="wp-tick"/>'
        f'<text x="{x(q * 900) - 2:.1f}" y="{top + ph - 2}" class="wp-tick-label" text-anchor="end">Q{q}</text>'
        for q in (1, 2, 3, 4)
    )
    lx, ly = coords[-1]
    return f"""<svg class="wp-chart" viewBox="0 0 {w} {h}" role="img" aria-label="Win probability chart">
      <defs>
        <clipPath id="wpt-{uid}"><rect x="{left}" y="{top}" width="{pw}" height="{ph / 2:.1f}"/></clipPath>
        <clipPath id="wpb-{uid}"><rect x="{left}" y="{mid:.1f}" width="{pw}" height="{ph / 2:.1f}"/></clipPath>
      </defs>
      <rect x="{left}" y="{top}" width="{pw}" height="{ph}" class="wp-bg"/>
      {ticks}
      <polygon points="{area}" fill="{home_c}" clip-path="url(#wpt-{uid})" class="wp-area"/>
      <polygon points="{area}" fill="{away_c}" clip-path="url(#wpb-{uid})" class="wp-area"/>
      <line x1="{left}" y1="{mid:.1f}" x2="{left + pw}" y2="{mid:.1f}" class="wp-mid"/>
      <polyline points="{line}" class="wp-line"/>
      <circle cx="{lx:.1f}" cy="{ly:.1f}" r="2.6" class="wp-dot"/>
      <text x="{left - 4}" y="{top + 8}" class="wp-team" text-anchor="end">{esc(home_abbr)}</text>
      <text x="{left - 4}" y="{top + ph - 1}" class="wp-team" text-anchor="end">{esc(away_abbr)}</text>
    </svg>"""


def render_scores(data, week):
    teams, rows = data["teams"], data["rows"]
    games = [g for g in data["games"] if g["week"] == week]
    nav = []
    if week > 1:
        nav.append(f'<a href="/scores?week={week - 1}">&larr; Week {week - 1}</a>')
    if week != data["week"]:
        nav.append(f'<a href="/scores">This week</a>')
    if week < E.SEASON_WEEKS:
        nav.append(f'<a href="/scores?week={week + 1}">Week {week + 1} &rarr;</a>')
    header = f"""<div class="scores-hero"><h2>Week {week} Scores</h2>
      <div class="scores-date">{' &middot; '.join(nav)}</div></div>"""
    if not games:
        return header + '<p class="empty">No games this week.</p>'

    live, upcoming, final = [], [], []
    for g in games:
        card = render_game_card(g, teams, rows)
        (live if g["state"] == "in" else upcoming if g["state"] == "pre" else final).append((g["date"], card))
    upcoming.sort()
    final.sort()
    cards = [c for _, c in live] + [c for _, c in upcoming] + [c for _, c in final]
    return header + f'<div class="scoreboard-grid">{"".join(cards)}</div>'


def render_game_card(g, teams, rows):
    is_live = g["state"] == "in"
    is_final = g["state"] == "post"
    started = is_live or is_final

    def team_line(tid, score, won):
        info = teams[tid]
        r = rows[tid]
        cls = "team-line" + (" won" if won else "") + (" lost" if is_final and not won and g["outcome"] != "T" else "")
        ball = '<span class="possession" title="Possession">&#9679;</span>' if is_live and g["possession"] == tid else ""
        score_html = f'<span class="team-score">{score}</span>' if started else ""
        return f"""<div class="{cls}">
          <span class="team-dot" style="background:{info['color']}"></span>
          <span class="team-nick">{esc(info['nick'])} <span class="team-rec">{fmt_rec(r['w'], r['l'], r['t'])}</span></span>
          {ball}{score_html}</div>"""

    home_won = is_final and g["outcome"] == "H"
    away_won = is_final and g["outcome"] == "A"
    if is_live:
        status = f'<span class="live-blip"></span>{esc(g["status_detail"])}'
    elif is_final:
        status = esc(g["status_detail"] or "Final")
    else:
        status = esc(kickoff_local(g["date"])) + (f' &middot; {esc(g["tv"])}' if g["tv"] else "")

    detail = ""
    if is_live:
        dd = esc(g["down_distance"] or "")
        rz = '<span class="red-zone">Red Zone</span>' if g["red_zone"] else ""
        lp = f'<div class="last-play">{esc(g["last_play"])}</div>' if g["last_play"] else ""
        detail = f'<div class="score-detail"><div class="live-now-row"><div class="live-now-state">{dd}</div>{rz}</div>{lp}</div>'

    wp_html = ""
    if not is_final:
        probs, source = game_probs(g)
        wp_html = render_wp_bar(g, teams, probs, source)
        live = store.live.get(g["id"])
        if is_live and live and live["timeline"]:
            away_c, home_c = teams[g["away"]]["color"], teams[g["home"]]["color"]
            if color_distance(away_c, home_c) < 90:
                away_c = teams[g["away"]]["alt"]
            wp_html += render_wp_chart(live["timeline"], teams[g["away"]]["abbr"], teams[g["home"]]["abbr"], away_c, home_c, g["id"])
        if wp_html:
            wp_html = f'<div class="wp-wrap">{wp_html}</div>'

    return f"""
    <article class="game-card">
      <div class="game-accent" style="background:linear-gradient(90deg, {teams[g['away']]['color']} 0 50%, {teams[g['home']]['color']} 50% 100%)"></div>
      <div class="game-card-inner">
        <div class="game-status{' live' if is_live else ''}">{status}</div>
        <div class="matchup">
          {team_line(g['away'], g['away_score'], away_won)}
          {team_line(g['home'], g['home_score'], home_won)}
        </div>
        {wp_html}
        {detail}
      </div>
    </article>"""


# ---------------------------------------------------- playoff picture page ----

def render_picture(data):
    teams, rows = data["teams"], data["rows"]
    panels = []
    for conf in E.CONFERENCES:
        snap = data["snapshots"][conf]
        notes = {}
        for winner, beaten, step, unresolved in snap["seed_notes"]:
            if beaten and step:
                notes.setdefault(winner, (beaten, step, unresolved))
        seed_rows = []
        for i, t in enumerate(snap["seeds"]):
            info, r = teams[t], rows[t]
            note = ""
            if t in notes:
                beaten, step, unresolved = notes[t]
                tied_here = [b for b in beaten if rows[b]["pct"] == r["pct"]]
                if tied_here:
                    names = ", ".join(teams[b]["abbr"] for b in tied_here)
                    note = (f'<div class="seed-note">Tied with {esc(names)} &mdash; still level after '
                            f'every step we can check (shown alphabetically)</div>') if unresolved else (
                        f'<div class="seed-note">Wins tiebreak over {esc(names)}: {esc(step)}</div>')
            kind = "DIV" if i < E.DIVISION_SEEDS else "WC"
            bye = " &middot; BYE" if i == 0 else ""
            mark = f' - {r["top_mark"]}' if r["top_mark"] else ""
            seed_rows.append(f"""<div class="seed-row" style="background:{info['color']};color:{text_on(info['color'])}">
              <span class="seed-num">{i + 1}</span><span class="seed-name">{esc(info['nick'])}{esc(mark)}</span>
              <span class="seed-rec">{fmt_rec(r['w'], r['l'], r['t'])}</span><span class="seed-kind">{kind}{bye}</span></div>{note}""")
        hunt = [t for t in snap["pool_order"] if t not in snap["seeds"] and not rows[t]["marks"].count("e")]
        out = [t for t in snap["pool_order"] if "e" in rows[t]["marks"]]
        hunt_html = ", ".join(f'{colored(t, teams)} ({fmt_rec(rows[t]["w"], rows[t]["l"], rows[t]["t"])})' for t in hunt) or "-"
        out_html = ", ".join(esc(teams[t]["nick"]) for t in out)
        panels.append(f"""<div class="league-panel"><h2>{conf} Playoff Picture</h2>
          {''.join(seed_rows)}
          <div class="hunt"><h3>In the hunt</h3>{hunt_html}</div>
          {f'<div class="eliminated-line">Eliminated: {out_html}</div>' if out else ''}</div>""")

    clinch = [s for s in data["scenarios"] if s["is_clinch"]]
    elim = [s for s in data["scenarios"] if not s["is_clinch"]]
    note = ("Every clinch and elimination here is proven. In the final week every remaining outcome is "
            "played out with the real tiebreakers; before that, from win totals, so a tiebreaker-only "
            "clinch can show up a week late but never wrong.")
    return f"""<div class="leagues">{''.join(panels)}</div>
<div class="scenarios">
  <h2>Week {data['week']} Clinching &amp; Elimination Scenarios</h2>
  <p class="empty">{esc(note)}</p>
  <div class="scenario-grid">
    {render_scenario_col("Clinching Scenarios", clinch, data, "Nobody can clinch anything this week.")}
    {render_scenario_col("Elimination Scenarios", elim, data, "Nobody can be eliminated this week.")}
  </div>
</div>"""


def render_scenario_col(title, items, data, empty):
    if not items:
        return f'<div class="scenario-col"><h3>{esc(title)}</h3><p class="empty">{esc(empty)}</p></div>'
    teams = data["teams"]
    by_id = {g["id"]: g for g in data["games"]}
    groups = {}
    for s in items:
        groups.setdefault(s["label"].split(" (")[0], []).append(s)
    order = [E.TARGETS[k][0] for k in ("top_seed", "division", "playoffs", "eliminated")]
    blocks = []
    for label in sorted(groups, key=lambda l: order.index(l) if l in order else 9):
        rows = []
        for s in groups[label]:
            info = teams[s["team"]]
            pct = s["chance"] * 100
            shown = "<0.1" if 0 < pct < 0.05 else (">99.9" if 99.95 <= pct < 100 else f"{pct:.1f}")
            est = s["chance_est"]
            ring_title = f"{shown}% chance this happens this week" + (
                " (ESPN pregame predictor for games not yet started)" if est else " (ESPN live win probability)")
            ring = (f'<span class="chance" title="{esc(ring_title)}"><span class="chance-ring" style="--p:{pct:.1f}"></span>'
                    f'{shown}%{"<sup>pre</sup>" if est else ""}</span>')
            extra = s["label"][len(label):]
            points = {t: 2 * r["w"] + r["t"] for t, r in data["rows"].items()}
            cases = [render_case(case, s, by_id, teams, points, ties) for case, ties in merge_tie_cases(s["cases"])]
            if len(cases) == 1:
                body = cases[0]
            else:
                body = '<ul class="case-list">' + "".join(f"<li>Case {i}: {c}</li>" for i, c in enumerate(cases, 1)) + "</ul>"
            rows.append(f"""<div class="spot-team-row" style="background:{info['color']};color:{text_on(info['color'])}">
                <span>{esc(info['nick'])}{esc(extra)}</span>{ring}</div>
              <div class="spot-scenario">{body}</div>""")
        blocks.append(f'<div class="spot-group"><h4>{esc(label)}</h4>{"".join(rows)}</div>')
    return f'<div class="scenario-col"><h3>{esc(title)}</h3>{"".join(blocks)}</div>'


def merge_tie_cases(cases):
    """Fold cases that share the same conditions and differ only in which one
    game may also end in a tie ("A lose or tie, B lose, C lose" / "A lose,
    B lose or tie, C lose" / ...) into one case: the strict conditions plus
    "any one of those can be a tie instead". Returns [(case, tie_games)]."""
    cases = [{i: frozenset(c) for i, c in case.items()} for case in cases]
    groups = {}
    for n, case in enumerate(cases):
        for g, c in case.items():
            if "T" in c and len(c) > 1:
                core = frozenset({**case, g: c - {"T"}}.items())
                groups.setdefault(core, {})[g] = n
    used, merged_at = set(), {}
    for core, members in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        if len(members) < 2 or used & set(members.values()):
            continue
        idxs = set(members.values())
        core_case = dict(core)
        idxs |= {n for n, c in enumerate(cases) if c == core_case}   # the all-strict case is inside the merge
        used |= idxs
        merged_at[min(idxs)] = (core_case, tuple(sorted(members)))
    out = []
    for n, case in enumerate(cases):
        if n in merged_at:
            out.append(merged_at[n])
        elif n not in used:
            out.append((case, ()))
    return out


def render_case(case, s, by_id, teams, s_points=None, tie_games=()):
    s_points = s_points or {}
    clauses = []
    tie_clauses = []
    x = s["team"]
    for idx, cond in sorted(case.items(), key=lambda kv: (x not in (by_id[s["games"][kv[0]]]["home"], by_id[s["games"][kv[0]]]["away"]), kv[0])):
        g = by_id[s["games"][idx]]
        h, a = g["home"], g["away"]
        cond = set(cond)
        if cond == {"T"}:
            text = f"{colored(a, teams)} and {colored(h, teams)} tie"
        else:
            # Phrase around the focus team when it's playing, otherwise
            # around the team that must not win.
            if x in (h, a):
                subj = x
            else:
                # The team that matters more to x's race: same division,
                # then same conference, then the stronger record.
                def weight(t):
                    return (teams[t]["div"] == teams[x]["div"], teams[t]["conf"] == teams[x]["conf"],
                            s_points.get(t, 0))
                subj = max((h, a), key=weight)
            side = "H" if subj == h else "A"
            other = a if subj == h else h
            if cond == {side}:
                verb = "beat"
            elif cond == {side, "T"}:
                verb = "win or tie vs"
            elif "T" in cond:
                verb = "lose or tie vs"
            else:
                verb = "lose to"
            text = f"{colored(subj, teams)} {verb} {'the ' if verb in ('beat', 'lose to') else ''}{colored(other, teams)}"
        if g["outcome"] is not None:
            met = g["outcome"] in cond
            if idx in tie_games and g["outcome"] == "T":
                # one tie in the group is allowed, a second one is not
                ties = sum(by_id[s["games"][j]]["outcome"] == "T" for j in tie_games)
                met = ties == 1
            cls = ("cond-met" if met else "cond-failed") if s["is_clinch"] else ("cond-met-elim" if met else "cond-failed-elim")
            text = f'<span class="cond {cls}">{text}</span>'
        (tie_clauses if idx in tie_games else clauses).append(text)
    if tie_clauses:
        n = len(tie_clauses)
        which = "either one" if n == 2 else f"any one of those {n}"
        clauses.append(", ".join(tie_clauses[:-1]) + " and " + tie_clauses[-1] + f" ({which} can be a tie instead)")
    return ", and<br>".join(clauses)


# ------------------------------------------------------- clinch board page ----

LOCK_SVG = (
    '<svg class="bracket-lock" viewBox="0 0 16 16" width="13" height="13" aria-label="Locked into this seed">'
    '<title>Locked into this seed</title>'
    '<path d="M4.5 7V5a3.5 3.5 0 0 1 7 0v2" fill="none" stroke="currentColor" stroke-width="1.8"/>'
    '<rect x="2.5" y="7" width="11" height="8" rx="1.5" fill="currentColor"/></svg>'
)


def render_clinch(data):
    teams, rows = data["teams"], data["rows"]
    panels = []
    for conf in E.CONFERENCES:
        snap = data["snapshots"][conf]
        groups = []
        for div in sorted(d for d in E.DIVISIONS if d.startswith(conf)):
            lines = []
            for t in snap["division_orders"][div]:
                r = rows[t]
                if not r["seeds"]:
                    continue
                badges = "".join(
                    f'<span class="clinch-badge {"div" if sd <= E.DIVISION_SEEDS else "wc"}">{sd}</span>'
                    if sd in r["seeds"] else '<span class="clinch-badge empty"></span>'
                    for sd in range(1, E.PLAYOFF_SEEDS + 1)
                )
                out = '<span class="clinch-badge out" title="Can still miss the playoffs">&ndash;</span>' if r["can_miss"] else '<span class="clinch-badge empty"></span>'
                lines.append(f"""<div class="clinch-team-row">{dot(t)}<span class="clinch-team-name">{esc(teams[t]['nick'])}</span>
                  <span class="clinch-badges">{badges}{out}</span></div>""")
            if lines:
                groups.append("".join(lines))
        body = '<div class="division-divider"></div>'.join(groups) or '<p class="empty">Everyone is eliminated.</p>'
        panels.append(f'<div class="clinch-panel"><h3>{conf}</h3>{body}</div>')
    exact_note = " &middot; ".join(
        f"{conf}: {'every remaining outcome checked' if data['exact_used'][conf] else 'proven from win totals'}"
        for conf in E.CONFERENCES)
    return f"""<div class="clinch-section">
  <h2>Reachable Playoff Seeds</h2>
  <p class="empty">Each team still alive, with every seed it can still finish in (1-4 division winners, 5-7 wild cards; &ndash; = can still miss). {exact_note}</p>
  <div class="leagues">{''.join(panels)}</div>
</div>
<div class="bracket-section">
  <h2>Bracket If The Season Ended Today</h2>
  <div class="bracket-wrap">{render_bracket(data)}</div>
</div>"""


def render_bracket(data):
    teams, rows = data["teams"], data["rows"]

    def box(t, seed, col, row, bye=False):
        info = teams[t]
        locked = rows[t]["seeds"] == [seed] and not rows[t]["can_miss"]
        tags = ('<span class="bye-tag">BYE</span>' if bye else "") + (LOCK_SVG if locked else "")
        right = f'<span class="bracket-right">{tags}</span>' if tags else ""
        return (f'<div class="bracket-box{" bye" if bye else ""}" style="grid-column:{col};grid-row:{row};'
                f'background:{info["color"]};color:{text_on(info["color"])}">'
                f'<span class="bracket-seed">{seed}</span>{esc(info["nick"])}{right}</div>')

    def fill(col, row, color):
        return f'<div class="bracket-box fill" style="grid-column:{col};grid-row:{row};background:{color}"></div>'

    parts = [
        '<div class="bracket-hdr" style="grid-column:1;grid-row:1">Wild Card</div>',
        '<div class="bracket-hdr" style="grid-column:3;grid-row:1">Divisional</div>',
        '<div class="bracket-hdr" style="grid-column:5;grid-row:1">Conference</div>',
        '<div class="bracket-hdr" style="grid-column:7;grid-row:1">Super Bowl</div>',
    ]
    for conf, offset, color in (("AFC", 2, "#c8102e"), ("NFC", 12, "#013369")):
        seeds = data["snapshots"][conf]["seeds"]
        if len(seeds) < E.PLAYOFF_SEEDS:
            continue
        parts.append(f'<div class="bracket-league-label" style="grid-row:{offset};color:{color}">{conf}</div>')
        base = offset + 1
        # Wild Card round: 2v7, 3v6, 4v5 (the 1 seed has the bye)
        for i, (hi, lo) in enumerate(((2, 7), (3, 6), (4, 5))):
            r = base + i * 3
            parts.append(box(seeds[hi - 1], hi, 1, r))
            parts.append(box(seeds[lo - 1], lo, 1, r + 1))
            parts.append(f'<div class="conn vert-left stub-left" style="grid-column:2;grid-row:{r}/span 2"></div>')
        # Divisional: 1 seed waits for the lowest remaining seed (reseeded)
        parts.append(box(seeds[0], 1, 3, base, bye=True))
        for r in (base + 1, base + 3, base + 4):
            parts.append(fill(3, r, color))
        parts.append(f'<div class="conn vert-left stub-left" style="grid-column:4;grid-row:{base}/span 2"></div>')
        parts.append(f'<div class="conn vert-left stub-left" style="grid-column:4;grid-row:{base + 3}/span 2"></div>')
        parts.append(fill(5, base, color))
        parts.append(fill(5, base + 3, color))
        parts.append(f'<div class="conn vert-left stub-left" style="grid-column:6;grid-row:{base}/span 4"></div>')
    parts.append('<div class="bracket-box fill sb" style="grid-column:7;grid-row:3/21;align-self:center;'
                 'background:linear-gradient(90deg,#c8102e 0 50%,#013369 50% 100%)"></div>')
    return f'<div class="bracket-full">{"".join(parts)}</div>'


# ------------------------------------------------------------ template ----

PAGE_TEMPLATE = """<!doctype html>
<html>
<head>
<meta charset="utf-8">
<title>NFL Playoff Picture</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Oswald:wght@500;600;700&display=swap" rel="stylesheet">
<script>
(function() {{
  var t = localStorage.getItem('nflPlayoffTheme') || 'light';
  document.documentElement.setAttribute('data-theme', t);
}})();
</script>
<style>
  :root {{ --bg: #ffffff; --panel: #f4f5f7; --border: #dde1e6; --text: #000000; --muted: #5f6b7a; --accent: #b45309; }}
  :root[data-theme="dark"] {{ --bg: #0b0d10; --panel: #14171c; --border: #24282f; --text: #e8e8e8; --muted: #8a8f98; --accent: #f5c542; }}
{team_css}
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; padding: 12px 20px 40px; background: var(--bg); color: var(--text); font-family: -apple-system, Segoe UI, Roboto, Arial, sans-serif; }}
  header {{ display: flex; align-items: center; justify-content: space-between; flex-wrap: wrap; gap: 8px; margin-bottom: 14px; }}
  h1 {{ font-size: 21px; margin: 0; letter-spacing: 0.02em; }}
  .meta {{ color: var(--muted); font-size: 13px; }}
  .btn-group button {{ background: var(--panel); color: var(--muted); border: 1px solid var(--border); padding: 3px 10px; border-radius: 6px; font-size: 14px; cursor: pointer; }}
  .leagues {{ display: grid; grid-template-columns: 1fr 1fr; gap: 20px; }}
  @media (max-width: 900px) {{ .leagues {{ grid-template-columns: 1fr; }} }}
  .league-panel h2 {{ font-size: 16px; letter-spacing: 0.1em; color: var(--muted); border-bottom: 2px solid var(--border); padding-bottom: 4px; margin: 0 0 10px; text-transform: uppercase; }}
  h3 {{ font-size: 13px; letter-spacing: 0.06em; color: var(--muted); text-transform: uppercase; margin: 14px 0 6px; }}
  .wc-block {{ margin-top: 16px; padding: 10px 12px 2px; border: 1px solid var(--border); border-radius: 8px; background: var(--panel); }}
  .wc-block h3 {{ margin-top: 2px; }}
  .seed-row {{ display: flex; align-items: center; gap: 8px; padding: 5px 9px; border-radius: 6px; margin-bottom: 3px; font-weight: 600; font-size: 14px; }}
  .seed-num {{ width: 18px; text-align: center; font-weight: 800; }}
  .seed-name {{ flex: 1; }}
  .seed-rec {{ font-variant-numeric: tabular-nums; font-size: 13px; opacity: 0.9; }}
  .seed-kind {{ font-size: 11px; opacity: 0.85; letter-spacing: 0.05em; min-width: 62px; text-align: right; }}
  .seed-note {{ font-size: 12px; color: var(--muted); margin: -1px 0 6px 34px; }}
  .hunt {{ font-size: 13.5px; line-height: 1.7; }}
  .dot {{ display: inline-block; width: 9px; height: 9px; border-radius: 50%; margin-right: 5px; vertical-align: middle; }}
  table.standings {{ width: 100%; table-layout: fixed; border-collapse: collapse; margin-bottom: 12px; font-size: 13.5px; }}
  table.standings td.next-cell {{ font-size: 11.5px; color: var(--muted); }}
  table.standings th {{ text-align: right; color: var(--muted); font-size: 11.5px; text-transform: uppercase; letter-spacing: 0.04em; padding: 2px 4px; border-bottom: 1px solid var(--border); }}
  table.standings th.label {{ text-align: left; color: var(--text); font-weight: 700; white-space: nowrap; }}
  table.standings td {{ padding: 3px 4px; text-align: right; border-bottom: 1px solid var(--border); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-variant-numeric: tabular-nums; }}
  table.standings td.team-cell {{ text-align: left; }}
  tr.cutoff-line td {{ border-bottom: 2px dashed var(--accent); }}
  .marker {{ font-weight: 400; color: var(--muted); font-size: 0.85em; }}
  .legend {{ margin-top: 6px; color: var(--muted); font-size: 12px; }}
  .eliminated-line {{ font-size: 13.5px; color: var(--muted); margin-top: 10px; }}
  .empty {{ color: var(--muted); font-size: 14px; font-style: italic; }}
  .scenarios {{ margin-top: 26px; border-top: 2px solid var(--border); padding-top: 14px; }}
  .scenarios > h2 {{ font-size: 17px; margin: 0 0 6px; }}
  .scenario-grid {{ display: grid; grid-template-columns: 1fr 1fr; gap: 24px; }}
  @media (max-width: 900px) {{ .scenario-grid {{ grid-template-columns: 1fr; }} }}
  .spot-group {{ margin-bottom: 14px; padding-top: 10px; border-top: 1px solid var(--border); }}
  .spot-group:first-child {{ padding-top: 0; border-top: none; }}
  .spot-group h4 {{ font-size: 13px; letter-spacing: 0.04em; color: var(--accent); text-transform: uppercase; font-weight: 800; margin: 0 0 8px; }}
  .spot-team-row {{ padding: 4px 8px; border-radius: 6px 6px 0 0; font-weight: 700; font-size: 13px; display: flex; align-items: center; justify-content: space-between; gap: 8px; }}
  .spot-scenario {{ padding: 6px 10px 10px; margin-bottom: 6px; border: 1px solid var(--border); border-top: none; border-radius: 0 0 6px 6px; font-size: 13px; line-height: 1.6; background: var(--panel); }}
  .case-list {{ margin: 4px 0 2px; padding-left: 18px; font-size: 13px; line-height: 1.6; color: var(--muted); }}
  .case-list li {{ margin-bottom: 2px; }}
  .chance {{ display: inline-flex; align-items: center; gap: 5px; font-size: 12px; font-weight: 800; font-variant-numeric: tabular-nums; flex: none; }}
  .chance sup {{ font-size: 8.5px; font-weight: 700; opacity: 0.8; margin-left: 1px; letter-spacing: 0.03em; }}
  .chance-ring {{ width: 16px; height: 16px; border-radius: 50%; flex: none;
    background: conic-gradient(currentColor calc(var(--p) * 1%), rgba(127,127,127,0.35) 0);
    -webkit-mask: radial-gradient(circle, transparent 4.5px, #000 5px); mask: radial-gradient(circle, transparent 4.5px, #000 5px); }}
  .cond {{ display: inline-block; padding: 2px 10px; border-radius: 999px; font-weight: 700; color: #fff; }}
  .cond strong {{ color: #fff !important; }}
  .cond-met {{ background: #16a34a; }} .cond-met::before {{ content: "\\2713 "; }}
  .cond-failed {{ background: #dc2626; }} .cond-failed::before {{ content: "\\2717 "; }}
  .cond-met-elim {{ background: #dc2626; }} .cond-met-elim::before {{ content: "\\2713 "; }}
  .cond-failed-elim {{ background: #16a34a; }} .cond-failed-elim::before {{ content: "\\2717 "; }}
  .scores-hero {{ display: flex; align-items: baseline; justify-content: space-between; gap: 12px; flex-wrap: wrap; margin-bottom: 22px; }}
  .scores-hero h2 {{ font-family: "Oswald", -apple-system, Segoe UI, Roboto, Arial, sans-serif; font-size: 30px; font-weight: 700; letter-spacing: 0.01em; text-transform: uppercase; margin: 0; }}
  .scores-date {{ color: var(--muted); font-size: 14px; }}
  .scores-date a {{ color: var(--muted); }}
  .scoreboard-grid {{ display: grid; grid-template-columns: repeat(4, 1fr); gap: 14px; }}
  @media (max-width: 1250px) {{ .scoreboard-grid {{ grid-template-columns: repeat(3, 1fr); }} }}
  @media (max-width: 900px) {{ .scoreboard-grid {{ grid-template-columns: repeat(2, 1fr); }} }}
  @media (max-width: 520px) {{ .scoreboard-grid {{ grid-template-columns: 1fr; }} }}
  .game-card {{ background: var(--panel); border: 1px solid var(--border); border-radius: 10px; overflow: hidden; box-shadow: 0 1px 2px rgba(0,0,0,0.05); display: flex; flex-direction: column; min-height: 200px; }}
  .game-accent {{ height: 4px; flex: none; }}
  .game-card-inner {{ padding: 12px 14px 14px; flex: 1; display: flex; flex-direction: column; }}
  .game-status {{ display: flex; align-items: center; gap: 6px; font-size: 11px; font-weight: 700; letter-spacing: 0.06em; text-transform: uppercase; color: var(--muted); margin-bottom: 9px; }}
  .game-status.live {{ color: #ef4444; }}
  .live-blip {{ width: 9px; height: 9px; border-radius: 50%; background: #ef4444; flex: none; animation: live-pulse 1.6s infinite; }}
  @media (prefers-reduced-motion: reduce) {{ .live-blip {{ animation: none; }} }}
  @keyframes live-pulse {{ 0% {{ box-shadow: 0 0 0 0 rgba(239,68,68,0.55); }} 70% {{ box-shadow: 0 0 0 7px rgba(239,68,68,0); }} 100% {{ box-shadow: 0 0 0 0 rgba(239,68,68,0); }} }}
  .matchup {{ display: flex; flex-direction: column; gap: 5px; }}
  .team-line {{ display: flex; align-items: center; gap: 7px; font-size: 15px; font-weight: 600; }}
  .team-line.lost {{ opacity: 0.55; font-weight: 500; }}
  .team-dot {{ width: 10px; height: 10px; border-radius: 50%; flex: none; }}
  .team-nick {{ flex: 1; }}
  .team-rec {{ font-size: 12px; font-weight: 400; color: var(--muted); margin-left: 3px; }}
  .possession {{ color: #b45309; font-size: 10px; }}
  .team-score {{ font-family: "Oswald", -apple-system, Segoe UI, Roboto, Arial, sans-serif; font-size: 21px; font-weight: 700; font-variant-numeric: tabular-nums; min-width: 1.3em; text-align: right; }}
  .score-detail {{ margin-top: 10px; padding-top: 10px; border-top: 1px solid var(--border); }}
  .live-now-row {{ display: flex; align-items: center; justify-content: space-between; gap: 8px; margin-bottom: 4px; }}
  .live-now-state {{ font-size: 12px; color: var(--accent); font-weight: 700; }}
  .red-zone {{ font-size: 10px; font-weight: 800; letter-spacing: 0.05em; text-transform: uppercase; background: #dc2626; color: #fff; padding: 1px 6px; border-radius: 4px; }}
  .last-play {{ font-size: 12px; line-height: 1.45; color: var(--text); display: -webkit-box; -webkit-line-clamp: 3; -webkit-box-orient: vertical; overflow: hidden; }}
  .wp-block {{ margin-top: 10px; }}
  .wp-label {{ font-size: 10.5px; letter-spacing: 0.06em; text-transform: uppercase; color: var(--muted); margin-bottom: 3px; }}
  .wp-tie {{ text-transform: none; letter-spacing: 0; }}
  .wp-row {{ display: flex; align-items: center; gap: 7px; }}
  .wp-pct {{ font-size: 12px; font-weight: 700; font-variant-numeric: tabular-nums; min-width: 40px; }}
  .wp-row .wp-pct:last-child {{ text-align: right; }}
  .wp-track {{ flex: 1; display: flex; height: 8px; border-radius: 4px; overflow: hidden; gap: 2px; background: var(--text); box-shadow: 0 0 0 1px var(--border); }}
  .wp-fill {{ height: 100%; min-width: 2px; }}
  .wp-chart {{ display: block; width: 100%; height: auto; margin-top: 8px; }}
  .wp-bg {{ fill: none; stroke: var(--border); stroke-width: 1; }}
  .wp-tick {{ stroke: var(--border); stroke-width: 1; stroke-dasharray: 2 3; }}
  .wp-tick-label {{ fill: var(--muted); font-size: 7px; }}
  .wp-area {{ opacity: 0.9; }}
  .wp-mid {{ stroke: var(--muted); stroke-width: 1; opacity: 0.7; }}
  .wp-line {{ fill: none; stroke: var(--text); stroke-width: 1.3; stroke-linejoin: round; }}
  .wp-dot {{ fill: var(--text); }}
  .wp-team {{ fill: var(--muted); font-size: 8px; font-weight: 700; }}
  footer {{ margin-top: 30px; color: var(--muted); font-size: 12px; }}
  .page-nav {{ display: flex; gap: 4px; margin-bottom: 10px; border-bottom: 1px solid var(--border); }}
  .page-nav a {{ display: inline-block; padding: 6px 14px; font-size: 14px; font-weight: 600; color: var(--muted); text-decoration: none; border-bottom: 2px solid transparent; margin-bottom: -1px; }}
  .page-nav a.active {{ color: var(--text); border-bottom-color: var(--accent); }}
  .ticker {{ border: 1px solid var(--border); border-radius: 6px; background: var(--panel); margin: 10px 0 16px; padding: 2px 0; max-height: 168px; overflow-y: auto; }}
  .ticker-row {{ display: flex; align-items: baseline; gap: 8px; padding: 5px 12px; font-size: 13px; }}
  .ticker-row + .ticker-row {{ border-top: 1px solid var(--border); }}
  .ticker-time {{ font-family: monospace; font-size: 11px; color: var(--muted); flex: none; }}
  .ticker-row.clinch .msg {{ color: var(--accent); }}
  .ticker-row.eliminated .msg {{ color: #dc2626; }}
  .clinch-panel {{ margin-bottom: 18px; }}
  .clinch-team-row {{ display: flex; align-items: center; gap: 8px; padding: 5px 2px; border-bottom: 1px solid var(--border); font-size: 14px; }}
  .clinch-team-name {{ flex: 1; }}
  .clinch-badges {{ display: flex; gap: 4px; }}
  .clinch-badge {{ display: inline-flex; align-items: center; justify-content: center; width: 20px; height: 20px; border-radius: 50%; font-size: 12px; font-weight: 700; }}
  .clinch-badge.div {{ background: #1d4ed8; color: #fff; }}
  .clinch-badge.wc {{ background: var(--accent); color: #1a1200; }}
  .clinch-badge.out {{ background: #9ca3af; color: #111; }}
  .clinch-badge.empty {{ background: transparent; }}
  .division-divider {{ border-top: 2px dashed var(--accent); margin: 6px 0; }}
  .bracket-wrap {{ overflow-x: auto; margin-top: 10px; }}
  .bracket-full {{ display: grid; grid-template-columns: 170px 22px 170px 22px 170px 22px 170px;
    grid-template-rows: 22px 22px repeat(8, 38px) 14px 22px repeat(8, 38px); min-width: 760px; }}
  .bracket-hdr {{ font-size: 11.5px; letter-spacing: 0.06em; text-transform: uppercase; color: var(--muted); text-align: center; padding-bottom: 6px; align-self: end; }}
  .bracket-league-label {{ grid-column: 1 / -1; font-size: 13px; font-weight: 800; letter-spacing: 0.06em; text-transform: uppercase; align-self: center; }}
  .bracket-box {{ display: flex; align-items: center; gap: 6px; height: 30px; padding: 0 8px; border-radius: 6px; font-size: 13px; font-weight: 700; align-self: center; overflow: hidden; white-space: nowrap; }}
  .bracket-box.fill {{ opacity: 0.85; }}
  .bracket-seed {{ display: inline-flex; align-items: center; justify-content: center; width: 16px; height: 16px; border-radius: 50%; background: rgba(255,255,255,0.35); font-size: 11px; flex: none; }}
  .bracket-box.bye {{ border: 1px dashed rgba(255,255,255,0.7); }}
  .bracket-right {{ margin-left: auto; display: inline-flex; align-items: center; gap: 5px; flex: none; }}
  .bracket-lock {{ flex: none; display: block; }}
  .bye-tag {{ font-size: 10px; font-weight: 800; letter-spacing: 0.05em; background: rgba(255,255,255,0.25); padding: 1px 5px; border-radius: 4px; flex: none; }}
  .conn {{ position: relative; align-self: stretch; }}
  .conn.vert-left {{ border-left: 2px solid var(--border); margin: 19px 0; }}
  .conn.stub-left::after {{ content: ''; position: absolute; top: 50%; left: 0; width: 100%; height: 2px; background: var(--border); }}
</style>
</head>
<body>
<header>
  <div><h1>NFL Playoff Picture</h1></div>
  <div class="btn-group"><button id="theme-toggle"></button></div>
</header>
<nav class="page-nav">
  <a href="/" class="{a_standings}">Standings</a>
  <a href="/scores" class="{a_scores}">Scores</a>
  <a href="/picture" class="{a_picture}">Playoff Picture</a>
  <a href="/clinch" class="{a_clinch}">Clinch Board</a>
</nav>
<div class="meta">{season_week} &middot; updated {updated} &middot; refreshing in <span id="countdown">{refresh}s</span> {error}</div>
{ticker}
{body}
<footer>Data: ESPN &middot; polled every {poll}s, page reloads every {refresh}s</footer>
<script>
function applyTheme(theme) {{
  document.documentElement.setAttribute('data-theme', theme);
  document.getElementById('theme-toggle').textContent = theme === 'dark' ? 'Light' : 'Dark';
  localStorage.setItem('nflPlayoffTheme', theme);
}}
document.getElementById('theme-toggle').addEventListener('click', function() {{
  var current = document.documentElement.getAttribute('data-theme') || 'light';
  applyTheme(current === 'dark' ? 'light' : 'dark');
}});
applyTheme(localStorage.getItem('nflPlayoffTheme') || 'light');
(function() {{ var R = {refresh}; var el = document.getElementById('countdown'); var K = 'refreshAt';
  // one refresh time per app, kept in the browser, so changing tabs doesn't restart the count
  var at = 0; try {{ at = +localStorage.getItem(K) || 0; }} catch (e) {{}}
  var now = Date.now(); if (at <= now || at > now + R * 1000) {{ at = now + R * 1000; try {{ localStorage.setItem(K, at); }} catch (e) {{}} }}
  function tick() {{ var s = Math.max(0, Math.ceil((at - Date.now()) / 1000)); if (el) el.textContent = s + 's';
    if (s === 0) {{ try {{ localStorage.setItem(K, Date.now() + R * 1000); }} catch (e) {{}} location.reload(); }} }}
  tick(); setInterval(tick, 1000); }})();
</script>
</body>
</html>
"""


def render_ticker():
    if not cache.events:
        return ""
    rows = "".join(
        f'<div class="ticker-row {e["kind"]}">{dot(e["tid"])}<span class="ticker-time">{esc(e["time"])}</span>'
        f'<span class="msg"><b>{esc(e["nick"])}</b> {esc(e["text"])}</span></div>'
        for e in cache.events)
    return f'<div class="ticker">{rows}</div>'


def render_page(active, body_fn, **kwargs):
    data, updated, error = cache.snapshot()
    error_html = f'&middot; <span style="color:#dc2626">last poll error: {esc(error)}</span>' if error else ""
    if data is None:
        body = '<p class="empty">Loading the season from ESPN&hellip; (the first load works out every team\'s playoff math, give it a moment)</p>'
        team_css, season_week = "", ""
    else:
        body = body_fn(data, **kwargs)
        team_css = team_color_css(data["teams"])
        season_week = f"{data['season']} season &middot; Week {data['week']}"
    return PAGE_TEMPLATE.format(
        refresh=PAGE_REFRESH_SECONDS, poll=POLL_SECONDS, updated=updated, error=error_html,
        team_css=team_css, season_week=season_week, ticker=render_ticker(), body=body,
        a_standings="active" if active == "standings" else "", a_scores="active" if active == "scores" else "",
        a_picture="active" if active == "picture" else "", a_clinch="active" if active == "clinch" else "",
    )


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        url = urlparse(self.path)
        query = parse_qs(url.query)
        try:
            if url.path in ("/", "/index.html"):
                page = render_page("standings", render_standings)
            elif url.path == "/scores":
                data = cache.snapshot()[0]
                week = data["week"] if data else 1
                try:
                    week = max(1, min(E.SEASON_WEEKS, int(query.get("week", [week])[0])))
                except ValueError:
                    pass
                page = render_page("scores", render_scores, week=week)
            elif url.path == "/picture":
                page = render_page("picture", render_picture)
            elif url.path == "/clinch":
                page = render_page("clinch", render_clinch)
            else:
                self.send_response(404)
                self.end_headers()
                return
        except Exception:
            traceback.print_exc()
            self.send_response(500)
            self.end_headers()
            return
        body = page.encode("utf-8")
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
    print(f"NFL playoff picture at {url}")
    try:
        webbrowser.open(url)
    except Exception:
        pass
    server.serve_forever()


if __name__ == "__main__":
    main()
