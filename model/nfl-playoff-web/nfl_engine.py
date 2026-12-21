"""NFL standings, tiebreakers and playoff math for nfl-playoff-web.

Stdlib only. Data comes from ESPN's keyless site API. Everything here works
on plain team ids / game dicts so it can be exercised against any season
(including a finished one, for testing) without the web server.

Points are counted in half-wins throughout (win = 2, tie = 1, loss = 0), so
a game always hands out exactly 2 points split 2-0, 1-1 or 0-2. That makes
"can these teams all stay under X" an exact flow problem, ties included.
"""

import json
import urllib.request
from collections import deque
from datetime import datetime, timezone
from itertools import combinations, permutations, product

SITE_API = "https://site.api.espn.com/apis/site/v2/sports/football/nfl"
# ESPN 403s browser-like and custom User-Agents; a curl one is served.
USER_AGENT = "curl/8.21.0"
SEASON_WEEKS = 18
PLAYOFF_SEEDS = 7
DIVISION_SEEDS = 4
WC_SPOTS = PLAYOFF_SEEDS - DIVISION_SEEDS

# Divisions haven't changed since 2002; ESPN abbreviations.
DIVISIONS = {
    "AFC East": ["BUF", "MIA", "NE", "NYJ"],
    "AFC North": ["BAL", "CIN", "CLE", "PIT"],
    "AFC South": ["HOU", "IND", "JAX", "TEN"],
    "AFC West": ["DEN", "KC", "LV", "LAC"],
    "NFC East": ["DAL", "NYG", "PHI", "WSH"],
    "NFC North": ["CHI", "DET", "GB", "MIN"],
    "NFC South": ["ATL", "CAR", "NO", "TB"],
    "NFC West": ["ARI", "LAR", "SF", "SEA"],
}
CONFERENCES = ("AFC", "NFC")


# ---------------------------------------------------------------- data ----

def fetch_json(url, timeout=20):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_teams():
    data = fetch_json(f"{SITE_API}/teams")
    div_of = {abbr: div for div, abbrs in DIVISIONS.items() for abbr in abbrs}
    teams = {}
    for entry in data["sports"][0]["leagues"][0]["teams"]:
        t = entry["team"]
        abbr = t["abbreviation"]
        div = div_of.get(abbr)
        if div is None:
            continue
        teams[t["id"]] = {
            "id": t["id"], "abbr": abbr, "nick": t.get("shortDisplayName") or t.get("name"),
            "name": t.get("displayName"), "color": "#" + (t.get("color") or "666666"),
            "alt": "#" + (t.get("alternateColor") or "999999"),
            "div": div, "conf": div.split()[0],
        }
    return teams


def _parse_event(ev, week):
    comp = ev["competitions"][0]
    status = comp.get("status", {})
    stype = status.get("type", {})
    home = next(c for c in comp["competitors"] if c["homeAway"] == "home")
    away = next(c for c in comp["competitors"] if c["homeAway"] == "away")

    def score(c):
        try:
            return int(float(c.get("score") or 0))
        except (TypeError, ValueError):
            return 0

    hs, as_ = score(home), score(away)
    completed = bool(stype.get("completed"))
    outcome = None
    if completed:
        outcome = "H" if hs > as_ else "A" if as_ > hs else "T"
    situation = comp.get("situation") or {}
    broadcasts = comp.get("broadcasts") or []
    return {
        "id": ev["id"], "week": week, "date": ev.get("date", ""),
        "home": home["team"]["id"], "away": away["team"]["id"],
        "home_score": hs, "away_score": as_,
        "state": stype.get("state", "pre"),  # pre / in / post
        "completed": completed, "outcome": outcome,
        "status_detail": stype.get("shortDetail") or stype.get("detail") or "",
        "period": status.get("period"), "clock": status.get("displayClock"),
        "possession": situation.get("possession"),
        "down_distance": situation.get("shortDownDistanceText") or situation.get("downDistanceText"),
        "red_zone": bool(situation.get("isRedZone")),
        "last_play": (situation.get("lastPlay") or {}).get("text"),
        "tv": ", ".join(n for b in broadcasts for n in b.get("names", [])),
    }


def fetch_week(season, week):
    data = fetch_json(f"{SITE_API}/scoreboard?dates={season}&seasontype=2&week={week}")
    return [_parse_event(ev, week) for ev in data.get("events", [])]


def fetch_current_week():
    data = fetch_json(f"{SITE_API}/scoreboard")
    week = (data.get("week") or {}).get("number")
    season = (data.get("season") or {}).get("year")
    stype = (data.get("season") or {}).get("type")
    return season, stype, week


def fetch_summary(event_id):
    return fetch_json(f"{SITE_API}/summary?event={event_id}")


# ------------------------------------------------------------ records ----

def points_of(outcome, side):
    """Half-win points a side gets from an outcome ('H'/'A'/'T')."""
    if outcome == "T":
        return 1
    return 2 if outcome == side else 0


class Records:
    """Per-team records under a set of decided outcomes.

    outcomes: {game_id: 'H'|'A'|'T'} for every decided game (real or
    hypothetical). scores: {game_id: (home_pts, away_pts)} for games whose
    real score is known - only those feed the points-based tiebreak steps.
    """

    def __init__(self, teams, games, outcomes, scores, base=None):
        """base: an existing Records for the same decided games; only the
        games in `games` get added on top (much faster in the exact solver's
        inner loop than rebuilding every team's season each time)."""
        self.teams = teams
        self.games = games
        self.outcomes = outcomes
        self.scores = scores
        if base is not None:
            self.results = {tid: list(v) for tid, v in base.results.items()}
        else:
            self.results = {tid: [] for tid in teams}  # tid -> [(opp, pts, gid, is_home)]
        for g in games:
            oc = outcomes.get(g["id"])
            if oc is None:
                continue
            h, a = g["home"], g["away"]
            if h in self.results:
                self.results[h].append((a, points_of(oc, "H"), g["id"], True))
            if a in self.results:
                self.results[a].append((h, points_of(oc, "A"), g["id"], False))

    def wlt(self, tid, filt=None):
        w = l = t = 0
        for opp, p, gid, is_home in self.results[tid]:
            if filt is not None and not filt(opp):
                continue
            if p == 2:
                w += 1
            elif p == 1:
                t += 1
            else:
                l += 1
        return w, l, t

    def pct(self, tid, filt=None):
        w, l, t = self.wlt(tid, filt)
        g = w + l + t
        return (w + 0.5 * t) / g if g else 0.0

    def points(self, tid):
        return sum(p for _, p, _, _ in self.results[tid])

    def same_div(self, a, b):
        return self.teams[a]["div"] == self.teams[b]["div"]

    def same_conf(self, a, b):
        return self.teams[a]["conf"] == self.teams[b]["conf"]

    def opponents(self, tid):
        return {opp for opp, _, _, _ in self.results[tid]}

    def net_points(self, tid, filt=None):
        """None if any counted game lacks a real score."""
        net = 0
        for opp, _, gid, is_home in self.results[tid]:
            if filt is not None and not filt(opp):
                continue
            sc = self.scores.get(gid)
            if sc is None:
                return None
            hs, as_ = sc
            net += (hs - as_) if is_home else (as_ - hs)
        return net

    def pf_pa(self, tid):
        pf = pa = 0
        for opp, _, gid, is_home in self.results[tid]:
            sc = self.scores.get(gid)
            if sc is None:
                return None
            hs, as_ = sc
            pf += hs if is_home else as_
            pa += as_ if is_home else hs
        return pf, pa


# ---------------------------------------------------------- tiebreaks ----
#
# Official procedure: https://www.nfl.com/standings/tie-breaking-procedures
# Each step returns {team: value} (higher is better), SKIP when the step
# doesn't apply to this group, or None when it can't be evaluated from what
# is known (e.g. strength of victory while other games are still
# hypothetical, or net touchdowns, which ESPN's feed doesn't give us). A
# None stops the procedure: the group stays unresolved and every member is
# treated as a possible winner.

SKIP = "skip"


class Tiebreaker:
    def __init__(self, recs, full_info):
        """full_info: every game's result is real (snapshot of the actual
        standings), so strength of victory/schedule and points are usable.
        False for hypothetical outcomes, where only steps decided by the
        tied clubs' own results are trusted."""
        self.r = recs
        self.full = full_info
        self._rank_cache = {}

    # -- individual steps --

    def h2h(self, group):
        gs = set(group)
        played = False
        vals = {}
        for t in group:
            w, l, ti = self.r.wlt(t, lambda o: o in gs)
            if w + l + ti:
                played = True
            vals[t] = (w + 0.5 * ti) / (w + l + ti) if (w + l + ti) else 0.0
        return vals if played else SKIP

    def h2h_if_played(self, group):
        a, b = group
        w, l, t = self.r.wlt(a, lambda o: o == b)
        if not (w + l + t):
            return SKIP
        return self.h2h(group)

    def h2h_sweep(self, group):
        """3+ clubs: applies only if one club beat each of the others, or
        one club lost to each of the others."""
        gs = set(group)
        vals = {}
        sweeper = loser = None
        for t in group:
            beat_all = lost_all = True
            for o in gs - {t}:
                w, l, ti = self.r.wlt(t, lambda x, o=o: x == o)
                if not (w + l + ti):
                    beat_all = lost_all = False
                    break
                if l or ti:
                    beat_all = False
                if w or ti:
                    lost_all = False
            if beat_all:
                sweeper = t
            if lost_all:
                loser = t
        if sweeper is not None:
            return {t: (1 if t == sweeper else 0) for t in group}
        if loser is not None:
            return {t: (-1 if t == loser else 0) for t in group}
        return SKIP

    def division(self, group):
        return {t: self.r.pct(t, lambda o, t=t: self.r.same_div(t, o)) for t in group}

    def _common_opps(self, group):
        common = None
        for t in group:
            opps = self.r.opponents(t)
            common = opps if common is None else common & opps
        return (common or set()) - set(group)

    def common(self, group, minimum=0):
        common = self._common_opps(group)
        vals = {}
        for t in group:
            w, l, ti = self.r.wlt(t, lambda o: o in common)
            if w + l + ti < minimum:
                return SKIP
            vals[t] = (w + 0.5 * ti) / (w + l + ti) if (w + l + ti) else 0.0
        return vals

    def common4(self, group):
        return self.common(group, minimum=4)

    def conference(self, group):
        return {t: self.r.pct(t, lambda o, t=t: self.r.same_conf(t, o)) for t in group}

    def sov(self, group):
        if not self.full:
            return None
        vals = {}
        for t in group:
            num = den = 0.0
            for opp, p, _, _ in self.r.results[t]:
                if p == 2:
                    w, l, ti = self.r.wlt(opp)
                    num += w + 0.5 * ti
                    den += w + l + ti
            vals[t] = num / den if den else 0.0
        return vals

    def sos(self, group):
        if not self.full:
            return None
        vals = {}
        for t in group:
            num = den = 0.0
            for opp, _, _, _ in self.r.results[t]:
                w, l, ti = self.r.wlt(opp)
                num += w + 0.5 * ti
                den += w + l + ti
            vals[t] = num / den if den else 0.0
        return vals

    def _combined_rank(self, pool_key, pool):
        if pool_key in self._rank_cache:
            return self._rank_cache[pool_key]
        pfpa = {t: self.r.pf_pa(t) for t in pool}
        if any(v is None for v in pfpa.values()):
            self._rank_cache[pool_key] = None
            return None

        def ranks(values, reverse):
            ordered = sorted(values.values(), reverse=reverse)
            return {t: ordered.index(v) + 1 for t, v in values.items()}

        pf_rank = ranks({t: v[0] for t, v in pfpa.items()}, True)
        pa_rank = ranks({t: v[1] for t, v in pfpa.items()}, False)
        combined = {t: pf_rank[t] + pa_rank[t] for t in pool}
        self._rank_cache[pool_key] = combined
        return combined

    def conf_rank(self, group):
        if not self.full:
            return None
        conf = self.r.teams[group[0]]["conf"]
        combined = self._combined_rank(conf, [t for t in self.r.teams if self.r.teams[t]["conf"] == conf])
        return None if combined is None else {t: -combined[t] for t in group}

    def all_rank(self, group):
        if not self.full:
            return None
        combined = self._combined_rank("ALL", list(self.r.teams))
        return None if combined is None else {t: -combined[t] for t in group}

    def _net(self, group, filt_for):
        if not self.full:
            return None
        vals = {}
        for t in group:
            v = self.r.net_points(t, filt_for(t))
            if v is None:
                return None
            vals[t] = v
        return vals

    def net_common(self, group):
        common = self._common_opps(group)
        return self._net(group, lambda t: (lambda o: o in common))

    def net_conf(self, group):
        return self._net(group, lambda t: (lambda o, t=t: self.r.same_conf(t, o)))

    def net_all(self, group):
        return self._net(group, lambda t: None)

    def net_td(self, group):
        return None  # touchdown counts aren't in the feed

    def coin(self, group):
        return None

    # -- procedures --

    def _run(self, group, steps, restart):
        for name, step in steps:
            vals = step(group)
            if vals is SKIP:
                continue
            if vals is None:
                return set(group), name, True
            best = max(vals.values())
            top = [t for t in group if vals[t] == best]
            if len(top) == 1:
                return {top[0]}, name, False
            if len(top) < len(group):
                return restart(top)
        return set(group), "coin toss", True

    def division_best(self, group):
        """Possible winners of a division tie -> (set, deciding step, unresolved)."""
        group = sorted(group)
        if len(group) == 1:
            return {group[0]}, None, False
        steps = [
            ("head-to-head", self.h2h), ("division record", self.division),
            ("common games", self.common), ("conference record", self.conference),
            ("strength of victory", self.sov), ("strength of schedule", self.sos),
            ("conference points ranking", self.conf_rank), ("overall points ranking", self.all_rank),
            ("net points in common games", self.net_common), ("net points", self.net_all),
            ("net touchdowns", self.net_td), ("coin toss", self.coin),
        ]
        return self._run(group, steps, self.division_best)

    def wildcard_best(self, group):
        """Possible winners of a wild-card (or division-winner seeding) tie."""
        group = sorted(group)
        if len(group) == 1:
            return {group[0]}, None, False
        by_div = {}
        for t in group:
            by_div.setdefault(self.r.teams[t]["div"], []).append(t)
        if len(by_div) == 1:
            return self.division_best(group)
        # Only the top club from each division stays in; with an
        # unresolved division tie, every possibility is carried along.
        options = []
        unresolved_any = False
        for members in by_div.values():
            if len(members) == 1:
                options.append(sorted(members))
            else:
                best, _, unresolved = self.division_best(members)
                unresolved_any |= unresolved
                options.append(sorted(best))
        winners = set()
        step_name = None
        for reduced in product(*options):
            reduced = sorted(reduced)
            if len(reduced) == 1:
                w, name, unres = {reduced[0]}, "division tiebreak", False
            elif len(reduced) == 2:
                steps = [
                    ("head-to-head", self.h2h_if_played), ("conference record", self.conference),
                    ("common games", self.common4), ("strength of victory", self.sov),
                    ("strength of schedule", self.sos), ("conference points ranking", self.conf_rank),
                    ("overall points ranking", self.all_rank), ("net conference points", self.net_conf),
                    ("net points", self.net_all), ("net touchdowns", self.net_td), ("coin toss", self.coin),
                ]
                w, name, unres = self._run(reduced, steps, self.wildcard_best)
            else:
                steps = [
                    ("head-to-head sweep", self.h2h_sweep), ("conference record", self.conference),
                    ("common games", self.common4), ("strength of victory", self.sov),
                    ("strength of schedule", self.sos), ("conference points ranking", self.conf_rank),
                    ("overall points ranking", self.all_rank), ("net conference points", self.net_conf),
                    ("net points", self.net_all), ("net touchdowns", self.net_td), ("coin toss", self.coin),
                ]
                w, name, unres = self._run(reduced, steps, self.wildcard_best)
            winners |= w
            step_name = step_name or name
            unresolved_any |= unres
        return winners, step_name, unresolved_any or len(winners) > 1

    def order(self, group, best_fn):
        """All possible orderings of a tied group, plus a note per pick for
        the first ordering: [(winner, beaten, step, unresolved)]."""
        if len(group) <= 1:
            return [tuple(group)], []
        best, name, unresolved = best_fn(group)
        orders = []
        first_notes = None
        for b in sorted(best):
            rest = [t for t in group if t != b]
            sub_orders, sub_notes = self.order(rest, best_fn)
            if first_notes is None:
                first_notes = [(b, rest, name, unresolved)] + sub_notes
            for o in sub_orders:
                orders.append((b,) + o)
        return orders, first_notes


def rank_teams(tb, team_ids, best_fn):
    """Rank by winning percentage, breaking equal-percentage groups with
    best_fn. Returns (possible positions {team: set of 0-based ranks},
    one representative order, notes)."""
    pct = {t: tb.r.pct(t) for t in team_ids}
    ordered = sorted(team_ids, key=lambda t: -pct[t])
    positions, rep, notes = {}, [], []
    i = 0
    while i < len(ordered):
        j = i
        while j < len(ordered) and pct[ordered[j]] == pct[ordered[i]]:
            j += 1
        group = ordered[i:j]
        orders, group_notes = tb.order(group, best_fn)
        for o in orders:
            for k, t in enumerate(o):
                positions.setdefault(t, set()).add(i + k)
        rep.extend(orders[0])
        notes.extend(group_notes)
        i = j
    return positions, rep, notes


def seed_conference(tb, conf):
    """Seeding with the full procedure. Returns (seed_sets, snapshot):
    seed_sets {team: set of possible seeds (8+ = out of the playoffs)} and
    snapshot = a single representative seeding with tiebreak notes."""
    teams = tb.r.teams
    conf_teams = [t for t in teams if teams[t]["conf"] == conf]
    divs = sorted({teams[t]["div"] for t in conf_teams})
    div_orders = {}
    winner_options = []
    for d in divs:
        members = [t for t in conf_teams if teams[t]["div"] == d]
        pos, rep, notes = rank_teams(tb, members, tb.division_best)
        div_orders[d] = (pos, rep, notes)
        winner_options.append(sorted(t for t, p in pos.items() if 0 in p))

    seed_sets = {t: set() for t in conf_teams}
    snapshot = None
    for winners in product(*winner_options):
        wpos, wrep, wnotes = rank_teams(tb, list(winners), tb.wildcard_best)
        pool = [t for t in conf_teams if t not in winners]
        ppos, prep, pnotes = rank_teams(tb, pool, tb.wildcard_best)
        for t, ps in wpos.items():
            seed_sets[t].update(p + 1 for p in ps)
        for t, ps in ppos.items():
            seed_sets[t].update(p + DIVISION_SEEDS + 1 for p in ps)
        if snapshot is None:
            snapshot = {
                "division_winners": list(winners), "division_orders": {d: v[1] for d, v in div_orders.items()},
                "division_notes": {d: v[2] for d, v in div_orders.items()},
                "seeds": wrep + prep[:WC_SPOTS], "pool_order": prep,
                "seed_notes": wnotes + pnotes,
            }
    return seed_sets, snapshot


# --------------------------------------------------------------- flow ----

class MaxFlow:
    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add(self, u, v, cap):
        self.adj[u].append([v, cap, len(self.adj[v])])
        self.adj[v].append([u, 0, len(self.adj[u]) - 1])

    def run(self, s, t):
        flow = 0
        while True:
            level = [-1] * self.n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, cap, _ in self.adj[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        q.append(v)
            if level[t] < 0:
                return flow
            it = [0] * self.n

            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(self.adj[u]):
                    e = self.adj[u][it[u]]
                    v, cap, rev = e
                    if cap > 0 and level[v] == level[u] + 1:
                        d = dfs(v, min(f, cap))
                        if d:
                            e[1] -= d
                            self.adj[v][rev][1] += d
                            return d
                    it[u] += 1
                return 0

            while True:
                f = dfs(s, 10 ** 9)
                if not f:
                    break
                flow += f


def feasible_caps(remaining, points, caps):
    """Can every remaining game be played so each capped team finishes with
    at most caps[t] points? Uncapped teams absorb anything. Exact: every
    integer split of a game's 2 points is a real result (W/T/L)."""
    need = [g for g in remaining if g[0] in caps or g[1] in caps]
    for t, c in caps.items():
        if points[t] > c:
            return False
    if not need:
        return True
    idx = {}
    teams = sorted({t for g in need for t in g if t in caps})
    n = 2 + len(need) + len(teams) + 1
    s, sink, free = 0, 1, 2 + len(need) + len(teams)
    for i, t in enumerate(teams):
        idx[t] = 2 + len(need) + i
    mf = MaxFlow(n)
    for gi, (h, a) in enumerate(need):
        node = 2 + gi
        mf.add(s, node, 2)
        for t in (h, a):
            mf.add(node, idx[t] if t in caps else free, 2)
    for t in teams:
        mf.add(idx[t], sink, caps[t] - points[t])
    mf.add(free, sink, 2 * len(need))
    return mf.run(s, sink) == 2 * len(need)


def feasible_floors(remaining, points, floors):
    """Can every floored team reach at least floors[t] points at once?"""
    need = {t: floors[t] - points[t] for t in floors if floors[t] > points[t]}
    if not need:
        return True
    games = [g for g in remaining if g[0] in need or g[1] in need]
    teams = sorted(need)
    n = 2 + len(games) + len(teams)
    s, sink = 0, 1
    idx = {t: 2 + len(games) + i for i, t in enumerate(teams)}
    mf = MaxFlow(n)
    for gi, (h, a) in enumerate(games):
        node = 2 + gi
        mf.add(s, node, 2)
        for t in (h, a):
            if t in need:
                mf.add(node, idx[t], 2)
    for t in teams:
        mf.add(idx[t], sink, need[t])
    return mf.run(s, sink) == sum(need.values())


# ------------------------------------------------------- bound checks ----
#
# "Could team X still finish at seed <= k?" and "could X still finish worse
# than k?", answered exactly at the level of win totals. A tie in the final
# standings is counted in whichever direction makes the event possible, so
# tiebreakers never cause a false claim here - they can only make a clinch
# or elimination show up later than it technically happened. The exact
# endgame solver (below) settles those in the final week.

class State:
    def __init__(self, teams, points, remaining):
        """points: {team: half-win points so far}; remaining: [(home, away)]
        still to be played."""
        self.teams = teams
        self.points = points
        self.remaining = remaining
        self.remaining_count = {t: 0 for t in teams}
        for h, a in remaining:
            self.remaining_count[h] += 1
            self.remaining_count[a] += 1

    def max_pts(self, t):
        return self.points[t] + 2 * self.remaining_count[t]

    def fix_team(self, x, result_pts):
        """New State with all of x's remaining games decided: x gets
        result_pts (2 = wins out, 0 = loses out) in each."""
        pts = dict(self.points)
        rest = []
        for h, a in self.remaining:
            if x in (h, a):
                opp = a if h == x else h
                pts[x] += result_pts
                pts[opp] += 2 - result_pts
            else:
                rest.append((h, a))
        return State(self.teams, pts, rest)

    def conf_divs(self, conf):
        divs = {}
        for t, info in self.teams.items():
            if info["conf"] == conf:
                divs.setdefault(info["div"], []).append(t)
        return divs


def can_finish_at_or_above(state, x, k, div_route=True):
    """Possible for x to finish seed <= k (k in 1..7)? div_route=False when
    x is already proven out of its division race."""
    s = state.fix_team(x, 2)
    m = s.points[x]
    conf = s.teams[x]["conf"]
    divs = s.conf_divs(conf)
    own_div = s.teams[x]["div"]
    others = [d for d in divs if d != own_div]
    rivals = [t for t in divs[own_div] if t != x]

    # Division-winner route: own division held to <= m, plus enough other
    # divisions held under x so at most k-1 division winners rank ahead.
    must_cap = max(0, DIVISION_SEEDS - min(k, DIVISION_SEEDS))
    for capped_divs in (combinations(others, must_cap) if div_route else ()):
        caps = {t: m for t in rivals}
        for d in capped_divs:
            for t in divs[d]:
                caps[t] = m
        if feasible_caps(s.remaining, s.points, caps):
            return True
    if k <= DIVISION_SEEDS:
        return False

    # Wild-card route: some set F of teams may finish above x; everyone else
    # in the conference is held to <= m. Within a division, one team in F
    # can be the division winner; the rest of F there are wild cards ahead
    # of x. Allowed: at most k-5 such wild cards.
    extra_allowed = k - DIVISION_SEEDS - 1
    conf_teams = [t for d in divs.values() for t in d if t != x]
    hot = [t for t in conf_teams if s.max_pts(t) > m]
    hot.sort(key=lambda t: -s.points[t])
    hot_by_div = {}
    for t in hot:
        hot_by_div.setdefault(s.teams[t]["div"], []).append(t)

    # Teams already past m are ahead of x no matter what, so every free set
    # contains them. Only maximal free sets need testing: freeing fewer
    # teams only adds caps, so if no maximal set works, nothing does.
    definite = {t for t in hot if s.points[t] > m}
    div_names = sorted(hot_by_div)
    lo = {d: max(0, sum(1 for t in hot_by_div[d] if t in definite) - 1) for d in div_names}
    if sum(lo.values()) > extra_allowed:
        return False
    seen = set()
    for extras in product(*(range(lo[d], extra_allowed + 1) for d in div_names)):
        if sum(extras) > extra_allowed:
            continue
        per_div = []
        for d, e in zip(div_names, extras):
            members = hot_by_div[d]
            must = [t for t in members if t in definite]
            optional = [t for t in members if t not in definite]
            size = min(len(members), 1 + e)
            per_div.append([tuple(must) + c for c in combinations(optional, size - len(must))])
        for choice in product(*per_div):
            free = frozenset(t for c in choice for t in c)
            if free in seen:
                continue
            seen.add(free)
            caps = {t: m for t in conf_teams if t not in free}
            if feasible_caps(s.remaining, s.points, caps):
                return True
    return False


def can_finish_below(state, x, k):
    """Possible for x to finish worse than seed k (k in 1..7; 'worse than 7'
    = missing the playoffs)?"""
    s = state.fix_team(x, 0)
    m = s.points[x]
    conf = s.teams[x]["conf"]
    divs = s.conf_divs(conf)
    own_div = s.teams[x]["div"]
    rivals = [t for t in divs[own_div] if t != x]
    others = [d for d in divs if d != own_div]

    def reachable(t):
        return s.max_pts(t) >= m

    # x not the division winner at all: that alone makes it worse than any
    # k <= 4 (it can't hold a division seed).
    lose_div = [r for r in rivals if reachable(r)]
    if k < DIVISION_SEEDS or k == DIVISION_SEEDS:
        for r in lose_div:
            if feasible_floors(s.remaining, s.points, {r: m}):
                return True
        # x wins the division but k other division winners finish ahead.
        if k < DIVISION_SEEDS:
            options = [[t for t in divs[d] if reachable(t)] for d in others]
            for chosen in combinations(range(len(others)), k):
                for picks in product(*(options[i] for i in chosen)):
                    if feasible_floors(s.remaining, s.points, {t: m for t in picks}):
                        return True
        return False

    # k >= 5: x must be a wild card (some rival ahead) with at least k-4
    # other non-division-winners ahead. A forced group of n teams in one
    # division guarantees n-1 wild cards (the division's winner may be one
    # of them); in x's own division every forced team beyond the winner
    # counts, and the winner itself is ahead of x anyway.
    needed = k - DIVISION_SEEDS
    candidates = [t for d in divs.values() for t in d if t != x and reachable(t)]
    candidates.sort(key=lambda t: -s.points[t])

    def wc_ahead(forced):
        count = 0
        for d, members in divs.items():
            n = sum(1 for t in members if t in forced)
            count += max(0, n - 1)
        return count

    # Search forced sets smallest-first; supersets of an infeasible set are
    # infeasible too, so dead branches are pruned.
    infeasible = []
    max_size = needed + len(divs)
    for size in range(1, max_size + 1):
        for combo in combinations(candidates, size):
            forced = set(combo)
            if not any(r in forced for r in rivals):
                continue
            if wc_ahead(forced) < needed:
                continue
            if any(bad <= forced for bad in infeasible):
                continue
            if feasible_floors(s.remaining, s.points, {t: m for t in forced}):
                return True
            infeasible.append(frozenset(forced))
    return False


def can_win_division(state, x):
    s = state.fix_team(x, 2)
    m = s.points[x]
    rivals = [t for t in s.teams if s.teams[t]["div"] == s.teams[x]["div"] and t != x]
    return feasible_caps(s.remaining, s.points, {t: m for t in rivals})


def can_lose_division(state, x):
    s = state.fix_team(x, 0)
    m = s.points[x]
    rivals = [t for t in s.teams if s.teams[t]["div"] == s.teams[x]["div"] and t != x]
    return any(s.max_pts(r) >= m and feasible_floors(s.remaining, s.points, {r: m}) for r in rivals)


EXACT_DIVISION_MAX = 3 ** 9


def exact_division(teams, games, state, x):
    """Settle x's division title through the real tiebreakers when win totals
    alone leave it open: every result of the open games of x and the rivals
    who could still catch it is tried, and the group is ranked with the
    division procedure. Returns (clinched, eliminated) or None if the space
    is too large. Call it only when win totals leave both open. Steps that
    depend on games not enumerated (strength of victory, points) count as
    able to go either way, so a claim is never false."""
    lo = state.fix_team(x, 0).points[x]
    div = teams[x]["div"]
    # rivals who can't reach x's floor finish behind it in every result set
    group = [x] + [t for t in teams if teams[t]["div"] == div and t != x and state.max_pts(t) >= lo]
    real = {g["id"]: g["outcome"] for g in games if g["outcome"] is not None}
    open_games = [g for g in games if g["outcome"] is None and (g["home"] in group or g["away"] in group)]
    if 3 ** len(open_games) > EXACT_DIVISION_MAX:
        return None
    base = Records(teams, [g for g in games if g["id"] in real], real, {})
    first = last = False
    for combo in product("HAT", repeat=len(open_games)):
        outcomes = {g["id"]: oc for g, oc in zip(open_games, combo)}
        recs = Records(teams, open_games, outcomes, {}, base=base)
        tb = Tiebreaker(recs, full_info=False)
        pos, _, _ = rank_teams(tb, group, tb.division_best)
        if 0 in pos[x]:
            first = True
        if pos[x] != {0}:
            last = True
        if first and last:
            break
    return (not last, not first)


def settle_divisions(teams, games, state, statuses):
    """Apply exact_division wherever win totals leave a division title open,
    and carry the result into the seed range."""
    for x, st in statuses.items():
        if st["clinched_division"] or st["eliminated_division"]:
            continue
        res = exact_division(teams, games, state, x)
        if res is None:
            continue
        st["clinched_division"], st["eliminated_division"] = res
        if st["clinched_division"]:
            st["seeds"] = [sd for sd in st["seeds"] if sd <= DIVISION_SEEDS]
            st["can_miss"] = False
            st["clinched_playoffs"] = True
            st["eliminated"] = False
        elif st["eliminated_division"]:
            st["seeds"] = [sd for sd in st["seeds"]
                           if sd > DIVISION_SEEDS and can_finish_at_or_above(state, x, sd, div_route=False)]
            st["eliminated"] = not st["seeds"]
            st["can_miss"] = st["can_miss"] or st["eliminated"]


EXACT_PLAYOFF_BUDGET = 3_000     # nodes per search
EXACT_PLAYOFF_SECONDS = 10       # per update; teams not reached keep the win-total answer


def exact_playoff(teams, games, state, x, clinch, div_out=False, budget=EXACT_PLAYOFF_BUDGET):
    """Settle a playoff berth (clinch=True) or an elimination (clinch=False)
    through the real tiebreakers when win totals alone leave it open.

    x is held to its worst case (loses out) for a clinch, its best case (wins
    out) for an elimination, which fixes its final total m. Teams that can't
    end level with m sit above or below x in every result set, so only the
    open games of teams that can finish exactly at m are branched on; a
    branch is dropped as soon as win totals settle it, and a fully branched
    result set is seeded with the real procedure (the remaining games, all
    between teams that can't tie x, are filled in either way: they can't
    change who ranks ahead of x). Returns True when proven (clinched, or
    eliminated), False when not, None when the search ran past `budget`
    nodes. div_out: x is proven out of its division race. Strength of
    victory and the points steps count as able to go either way, so a claim
    is never false."""
    conf = teams[x]["conf"]
    x_wins = not clinch
    fixed = {}
    for g in games:
        if g["outcome"] is None and x in (g["home"], g["away"]):
            fixed[g["id"]] = "H" if (g["home"] == x) == x_wins else "A"
    s0 = build_state(teams, games, fixed)
    m = s0.points[x]
    tied = {t for t in teams if teams[t]["conf"] == conf and t != x and s0.points[t] <= m <= s0.max_pts(t)}
    branch = [g for g in games if g["outcome"] is None and g["id"] not in fixed
              and (g["home"] in tied or g["away"] in tied)]
    real = {g["id"]: g["outcome"] for g in games if g["outcome"] is not None}
    base = Records(teams, [g for g in games if g["id"] in real], real, {})
    rest = [g for g in games if g["outcome"] is None]
    conf_teams = {t: teams[t] for t in teams if teams[t]["conf"] == conf}
    nodes = 0
    div_route = not div_out

    def found(assigned):
        """True if this partial result set settles the question against the
        claim (x makes it, for an elimination; x misses, for a clinch)."""
        nonlocal nodes
        nodes += 1
        if nodes > budget:
            raise OverflowError
        st = build_state(teams, games, {**fixed, **assigned})
        if clinch:
            if not can_finish_below(st, x, PLAYOFF_SEEDS):
                return False
            if not can_finish_at_or_above(st, x, PLAYOFF_SEEDS, div_route):
                return True
        else:
            if not can_finish_at_or_above(st, x, PLAYOFF_SEEDS, div_route):
                return False
            if not can_finish_below(st, x, PLAYOFF_SEEDS):
                return True
        i = len(assigned)
        if i == len(branch):
            outcomes = {g["id"]: "H" for g in rest}
            outcomes.update(fixed)
            outcomes.update(assigned)
            recs = Records(teams, rest, outcomes, {}, base=base)
            seeds = _seed_subset(Tiebreaker(recs, full_info=False), conf_teams)[x]
            return any(sd > PLAYOFF_SEEDS for sd in seeds) if clinch else any(sd <= PLAYOFF_SEEDS for sd in seeds)
        g = branch[i]
        return any(found({**assigned, g["id"]: oc}) for oc in OUTCOMES_ORDER)

    try:
        return not found({})
    except OverflowError:
        return None


_PLAYOFF_CACHE = {}


def settle_playoffs(teams, games, state, statuses):
    """Apply exact_playoff wherever win totals leave a berth or an
    elimination open, and carry the result into the seed range. Results are
    kept until a game result changes; searches stop after
    EXACT_PLAYOFF_SECONDS per update and pick up on the next one."""
    import time
    stop = time.monotonic() + EXACT_PLAYOFF_SECONDS
    sig = tuple(sorted((g["id"], g["outcome"]) for g in games))
    if _PLAYOFF_CACHE.get("sig") != sig:
        _PLAYOFF_CACHE.clear()
        _PLAYOFF_CACHE["sig"] = sig

    def solve(x, clinch, div_out):
        key = (x, clinch, div_out)
        if key not in _PLAYOFF_CACHE:
            if time.monotonic() > stop:
                return None
            _PLAYOFF_CACHE[key] = exact_playoff(teams, games, state, x, clinch=clinch, div_out=div_out)
        return _PLAYOFF_CACHE[key]

    for x, st in statuses.items():
        if st["eliminated"] or st["clinched_playoffs"]:
            continue
        if solve(x, False, st["eliminated_division"]):
            st["eliminated"] = True
            st["eliminated_division"] = True
            st["seeds"] = []
            st["can_miss"] = True
        elif solve(x, True, st["eliminated_division"]):
            st["clinched_playoffs"] = True
            st["can_miss"] = False


def team_status(state, x):
    """Proven facts and possible seeds for x from win totals alone."""
    le = {k: can_finish_at_or_above(state, x, k) for k in range(1, PLAYOFF_SEEDS + 1)}
    gt = {k: can_finish_below(state, x, k) for k in range(1, PLAYOFF_SEEDS + 1)}
    # Seed s shows as possible when "at or above s" and "below s-1" are both
    # possible - a superset of the exactly-reachable seeds.
    seeds = [sd for sd in range(1, PLAYOFF_SEEDS + 1) if le[sd] and (sd == 1 or gt[sd - 1])]
    can_miss = gt[PLAYOFF_SEEDS]
    return {
        "le": le, "gt": gt, "seeds": seeds, "can_miss": can_miss,
        "clinched_playoffs": not gt[PLAYOFF_SEEDS],
        "eliminated": not le[PLAYOFF_SEEDS],
        "clinched_top_seed": not gt[1],
        "clinched_division": not can_lose_division(state, x),
        "eliminated_division": not can_win_division(state, x),
    }


def build_state(teams, games, extra_outcomes=None):
    """State from real results plus any hypothetical ones layered on top."""
    extra_outcomes = extra_outcomes or {}
    points = {t: 0 for t in teams}
    remaining = []
    for g in games:
        oc = extra_outcomes.get(g["id"], g["outcome"])
        if oc is None:
            remaining.append((g["home"], g["away"]))
        else:
            points[g["home"]] += points_of(oc, "H")
            points[g["away"]] += points_of(oc, "A")
    return State(teams, points, remaining)


# ------------------------------------------------------ exact endgame ----
#
# When few enough games are left, every combination of results for the
# games that matter is tried and seeded with the real procedure. Steps that
# depend only on the tied clubs' own results (head-to-head, division,
# common games, conference record) are exact; strength of victory and the
# points steps depend on games we don't enumerate, so they count as able to
# go either way.

EXACT_MAX_OUTCOMES = 60_000


def exact_conference(teams, games, conf, relevant, fixed=None, limit=EXACT_MAX_OUTCOMES):
    """{team: set of possible seeds} for `relevant` teams of conf over every
    result of their undecided games (with `fixed` outcomes applied), or None
    if the space is too large."""
    fixed = fixed or {}
    real = {g["id"]: g["outcome"] for g in games if g["outcome"] is not None}
    open_games = [
        g for g in games
        if g["outcome"] is None and g["id"] not in fixed
        and (g["home"] in relevant or g["away"] in relevant)
    ]
    if 3 ** len(open_games) > limit:
        return None
    sub_teams = {t: teams[t] for t in teams if teams[t]["conf"] == conf and t in relevant}
    decided = dict(real)
    decided.update(fixed)
    base_recs = Records(teams, [g for g in games if g["id"] in decided], decided, {})
    result = {t: set() for t in sub_teams}
    for combo in product("HAT", repeat=len(open_games)):
        outcomes = {g["id"]: oc for g, oc in zip(open_games, combo)}
        recs = Records(teams, open_games, outcomes, {}, base=base_recs)
        tb = Tiebreaker(recs, full_info=False)
        seed_sets = _seed_subset(tb, sub_teams)
        for t, s in seed_sets.items():
            result[t] |= s
    return result


def exact_table(teams, games, conf, relevant, limit=EXACT_MAX_OUTCOMES):
    """Every result of the conference's remaining relevant games, each with
    its possible seeds: (open game ids, [(results tuple, {team: seeds})]),
    or None if too large. Built once and shared by every scenario and the
    reachable-seed display in the final week."""
    real = {g["id"]: g["outcome"] for g in games if g["outcome"] is not None}
    open_games = [g for g in games if g["outcome"] is None and (g["home"] in relevant or g["away"] in relevant)]
    if 3 ** len(open_games) > limit:
        return None
    sub_teams = {t: teams[t] for t in teams if teams[t]["conf"] == conf and t in relevant}
    base_recs = Records(teams, [g for g in games if g["id"] in real], real, {})
    rows = []
    for combo in product(OUTCOMES_ORDER, repeat=len(open_games)):
        outcomes = {g["id"]: oc for g, oc in zip(open_games, combo)}
        recs = Records(teams, open_games, outcomes, {}, base=base_recs)
        rows.append((combo, _seed_subset(Tiebreaker(recs, full_info=False), sub_teams)))
    return [g["id"] for g in open_games], rows


OUTCOMES_ORDER = ("H", "A", "T")


def _seed_subset(tb, sub_teams):
    """seed_conference restricted to the given (relevant) teams."""
    divs = sorted({info["div"] for info in sub_teams.values()})
    winner_options = []
    for d in divs:
        members = [t for t in sub_teams if sub_teams[t]["div"] == d]
        pos, _, _ = rank_teams(tb, members, tb.division_best)
        winner_options.append(sorted(t for t, p in pos.items() if 0 in p))
    seeds = {t: set() for t in sub_teams}
    for winners in product(*winner_options):
        wpos, _, _ = rank_teams(tb, list(winners), tb.wildcard_best)
        pool = [t for t in sub_teams if t not in winners]
        ppos, _, _ = rank_teams(tb, pool, tb.wildcard_best)
        for t, ps in wpos.items():
            seeds[t].update(p + 1 for p in ps)
        for t, ps in ppos.items():
            seeds[t].update(p + DIVISION_SEEDS + 1 for p in ps)
    return seeds


def relevant_teams(state, conf, statuses):
    """Teams that can matter to seeds 1-7: anyone not provably out, plus
    anyone who could still finish level with one of them (a tied club takes
    part in a multi-club tiebreak even if it can't make it)."""
    conf_teams = [t for t in state.teams if state.teams[t]["conf"] == conf]
    alive = [t for t in conf_teams if not statuses[t]["eliminated"]]
    if not alive:
        return set()
    floor = min(state.points[t] for t in alive)
    return {t for t in conf_teams if t in alive or state.max_pts(t) >= floor}


# ---------------------------------------------------------- scenarios ----
#
# This week's clinching / elimination scenarios. For one team and one
# target, every result (home win, away win, tie) of the week's games that
# can affect it is tried; the status after each result set comes from the
# exact solver when that result set finishes the season for the conference,
# otherwise from the win-total proofs. Minimal conditions are then read off
# the set of result sets that succeed, NFL style ("BUF win or tie + MIA
# loss"), and the full success set is kept so the chance of the scenario
# can be priced exactly from per-game probabilities later.

OUTCOMES = ("H", "A", "T")
# Conditions a single game can carry in a case, most general first.
CONDITION_SETS = [frozenset("HT"), frozenset("AT"), frozenset("H"), frozenset("A"), frozenset("T")]
MAX_SCENARIO_GAMES = 9

TARGETS = {
    # key: (label, is_clinch)
    "division": ("Division title", True),
    "top_seed": ("No. 1 seed & bye", True),
    "playoffs": ("Playoff berth", True),
    "eliminated": ("Eliminated from playoffs", False),
}


def _target_met(state, x, target, exact_seeds=None):
    """For a clinch target: is it now guaranteed? For 'eliminated': is x now
    out? exact_seeds (a set of possible final seeds) overrides the proofs
    when the season is fully decided for this conference."""
    if exact_seeds is not None:
        if target == "division":
            return bool(exact_seeds) and max(exact_seeds) <= DIVISION_SEEDS
        if target == "top_seed":
            return exact_seeds == {1}
        if target == "playoffs":
            return bool(exact_seeds) and max(exact_seeds) <= PLAYOFF_SEEDS
        return all(s > PLAYOFF_SEEDS for s in exact_seeds)
    if target == "division":
        return not can_lose_division(state, x)
    if target == "top_seed":
        return not can_finish_below(state, x, 1)
    if target == "playoffs":
        return not can_finish_below(state, x, PLAYOFF_SEEDS)
    return not can_finish_at_or_above(state, x, PLAYOFF_SEEDS)


def _involved_teams(state, x, target):
    """Teams whose results this week can move x's target at all (in terms of
    the proofs above): x plus anyone who could finish level with or ahead
    of it."""
    conf = state.teams[x]["conf"]
    conf_teams = [t for t in state.teams if state.teams[t]["conf"] == conf and t != x]
    if target == "eliminated":
        bar = state.max_pts(x)
    else:
        bar = state.points[x]
    if target == "division":
        conf_teams = [t for t in conf_teams if state.teams[t]["div"] == state.teams[x]["div"]]
    return {x} | {t for t in conf_teams if state.max_pts(t) >= bar}


def week_scenario(teams, games, week, x, target, relevant, table=None):
    """Scenario for x/target over this week's undecided games, or None if
    nothing this week can change it (or it's already decided). Returns
    {"games": [game ids], "success": bitmask over 3**n result sets,
     "cases": [{game_id: frozenset(outcomes)}]}."""
    base_state = build_state(teams, games)
    if _target_met(base_state, x, target):
        return None
    conf = teams[x]["conf"]
    later = [g for g in games if g["outcome"] is None and g["week"] > week
             and (teams[g["home"]]["conf"] == conf or teams[g["away"]]["conf"] == conf)]
    season_decided_after = not later
    if season_decided_after and table is not None:
        return _week_scenario_exact(x, target, table)
    involved = _involved_teams(base_state, x, target)
    week_games = [
        g for g in games
        if g["week"] == week and g["outcome"] is None and (g["home"] in involved or g["away"] in involved)
    ]
    if not week_games or len(week_games) > MAX_SCENARIO_GAMES:
        return None
    # Quick pre-check with one deliberately impossible extreme week: for a
    # clinch, x wins and every other involved team loses (even both sides of
    # a rival-vs-rival game); for an elimination, the reverse. Results only
    # push the target one way, so if even this extreme doesn't change it,
    # no real result set can, and the full search is skipped.
    is_clinch = TARGETS[target][1]
    pts = dict(base_state.points)
    for g in week_games:
        for t in (g["home"], g["away"]):
            if t == x:
                pts[t] += 2 if is_clinch else 0
            elif t in involved:
                pts[t] += 0 if is_clinch else 2
            else:
                pts[t] += 1
    week_ids = {g["id"] for g in week_games}
    rest = [(g["home"], g["away"]) for g in games if g["outcome"] is None and g["id"] not in week_ids]
    if not _target_met(State(teams, pts, rest), x, target):
        return None
    success = 0
    n = len(week_games)
    cache = {}
    for idx, combo in enumerate(product(OUTCOMES, repeat=n)):
        extra = {g["id"]: oc for g, oc in zip(week_games, combo)}
        if season_decided_after:
            # Anything else still open for the conference is played out
            # inside the exact solver, so "met" means met in every outcome.
            ex = exact_conference(teams, games, conf, relevant, fixed=extra)
            if ex is None:
                met = False
            elif x not in ex:
                met = target == "eliminated"
            else:
                met = _target_met(None, x, target, exact_seeds=ex[x])
        else:
            st = build_state(teams, games, extra)
            key = tuple(sorted((t, st.points[t]) for t in involved))
            if key not in cache:
                cache[key] = _target_met(st, x, target)
            met = cache[key]
        if met:
            success |= 1 << idx
    if not success:
        return None
    return {"games": [g["id"] for g in week_games], "success": success,
            "cases": minimal_cases(n, success)}


def _week_scenario_exact(x, target, table):
    """Final week: read the scenario straight off the exact table. A result
    set of the chosen games succeeds only if the target holds in every
    outcome of the conference's other open games."""
    open_ids, rows = table
    if not rows or x not in rows[0][1]:
        return None
    now = set()
    for _, seeds in rows:
        now |= seeds[x]
    if _target_met(None, x, target, exact_seeds=now):
        return None
    # Games whose result changes whether the target is met at all.
    n_all = len(open_ids)
    met = [_target_met(None, x, target, exact_seeds=seeds[x]) for _, seeds in rows]
    if not any(met):
        return None
    matters = []
    for i in range(n_all):
        groups = {}
        for (combo, _), ok in zip(rows, met):
            key = combo[:i] + combo[i + 1:]
            groups.setdefault(key, set()).add(ok)
        if any(len(v) > 1 for v in groups.values()):
            matters.append(i)
    if not matters or len(matters) > MAX_SCENARIO_GAMES:
        return None
    n = len(matters)
    all_ok = {}
    for (combo, _), ok in zip(rows, met):
        key = tuple(combo[i] for i in matters)
        all_ok[key] = all_ok.get(key, True) and ok
    success = 0
    for idx, key in enumerate(product(OUTCOMES, repeat=n)):
        if all_ok.get(key):
            success |= 1 << idx
    if not success:
        return None
    return {"games": [open_ids[i] for i in matters], "success": success, "cases": minimal_cases(n, success)}


def _outcome_masks(n):
    """masks[i][o]: bitmask of result-set indices where game i had outcome o
    (result sets are enumerated as itertools.product(OUTCOMES, repeat=n))."""
    total = 3 ** n
    masks = [{o: 0 for o in OUTCOMES} for _ in range(n)]
    for idx in range(total):
        rem = idx
        digits = []
        for _ in range(n):
            digits.append(rem % 3)
            rem //= 3
        # product() varies the LAST position fastest
        for i in range(n):
            masks[n - 1 - i][OUTCOMES[digits[i]]] |= 1 << idx
    return masks


def minimal_cases(n, success, budget=4_000_000):
    """Smallest sets of per-game conditions that each guarantee success,
    searched from 1 game up until every successful result set is covered
    (or the work budget runs out). A case is kept only if nothing already
    found is at least as general."""
    total_mask = (1 << (3 ** n)) - 1
    fail = total_mask & ~success
    masks = _outcome_masks(n)
    cond_masks = [{c: _or_masks(masks[i], c) for c in CONDITION_SETS} for i in range(n)]
    found = []  # [(frozenset of game idx, {idx: condition set})]
    covered = 0
    work = 0

    def subsumed(case):
        for games_f, conds_f in found:
            if games_f <= set(case) and all(case[i] <= conds_f[i] for i in games_f):
                return True
        return False

    for size in range(1, n + 1):
        if covered == success or work > budget:
            break
        for subset in combinations(range(n), size):
            for conds in product(CONDITION_SETS, repeat=size):
                work += 1
                case = dict(zip(subset, conds))
                if subsumed(case):
                    continue
                m = total_mask
                for i, cond in case.items():
                    m &= cond_masks[i][cond]
                    if not m:
                        break
                if m and not (m & fail):
                    found.append((frozenset(subset), case))
                    covered |= m
    return [case for _, case in found]


def _or_masks(game_masks, cond):
    m = 0
    for o in cond:
        m |= game_masks[o]
    return m


def scenario_probability(week_game_ids, success, probs):
    """Exact chance the success set happens: probs[game_id] = (pH, pA, pT);
    decided games are (1,0,0)-style certainties."""
    n = len(week_game_ids)
    total = 0.0
    for idx, combo in enumerate(product(OUTCOMES, repeat=n)):
        if not (success >> idx) & 1:
            continue
        p = 1.0
        for gid, oc in zip(week_game_ids, combo):
            p *= probs[gid][OUTCOMES.index(oc)]
            if p == 0:
                break
        total += p
    return total
