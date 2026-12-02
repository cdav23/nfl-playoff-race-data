#!/usr/bin/env python3
"""Ratings, game odds and the season + playoff simulation for the NFL
predictor. Seeding uses nfl-playoff-web's real tiebreak procedure
(nfl_engine.py): strength of victory/schedule come from each simulated
season's records; the points-based steps need real scores, so a simulated
season skips them and goes to a (random) coin toss."""

import math
import random
from array import array
from collections import Counter, defaultdict

from nfl_data import NE

MARGIN_SD = 13.5        # NFL spread -> win probability
MARGIN_CAP = 24         # blowouts beyond three scores say little more
TIE_PROB = 0.003        # about one game in 300 ends tied
RATING_SD = 2.5         # how far a team's true strength may differ from its rating, per simulated season
LONG_RUN_HOME = 1.6     # points; recent NFL seasons' home edge, steadies the thin early-season fit
RIDGE = 4.0             # games' worth of pull toward the Sagarin/FPI prior when fitting this season's scores


def phi(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))

# ---------- ratings ----------

def fit_ratings(games, teams, prior, iters=60):
    """Least-squares point ratings from capped margins this season, pulled
    toward the prior. Returns (ratings, fitted home edge)."""
    by_team = defaultdict(list)
    for g in games:
        if not g["completed"]:
            continue
        m = max(-MARGIN_CAP, min(MARGIN_CAP, g["home_score"] - g["away_score"]))
        hf = 0.0 if g.get("neutral") else 1.0
        by_team[g["home"]].append((g["away"], m, hf))
        by_team[g["away"]].append((g["home"], -m, -hf))
    r = dict(prior)
    home = 1.5
    for _ in range(iters):
        for t in teams:
            gl = by_team.get(t, [])
            r[t] = (sum(m + r[o] - hf * home for o, m, hf in gl) + RIDGE * prior[t]) / (len(gl) + RIDGE)
        num = den = 0.0
        for t, gl in by_team.items():
            for o, m, hf in gl:
                if hf > 0:
                    num += m - (r[t] - r[o])
                    den += 1
        if den:
            home = max(0.0, min(3.0, num / den))
        mean = sum(r.values()) / len(r)
        r = {t: v - mean for t, v in r.items()}
    return r, home


def blend_ratings(games, teams, sagarin, sag_home, fpi):
    """Sagarin and FPI (each centered on the league average) as the prior,
    refit against this season's scores; the three are averaged."""
    def centered(src):
        vals = [v for v in src.values() if v is not None]
        mean = sum(vals) / len(vals) if vals else 0.0
        return {t: v - mean for t, v in src.items() if v is not None}

    sag = centered({t: sagarin.get(t) for t in teams})
    fp = centered({t: (fpi.get(t) or {}).get("fpi") for t in teams})
    prior = {}
    for t in teams:
        xs = [x for x in (sag.get(t), fp.get(t)) if x is not None]
        prior[t] = sum(xs) / len(xs) if xs else 0.0
    own, home = fit_ratings(games, teams, prior)
    out = {}
    for t in teams:
        xs = [own[t]] + [x for x in (sag.get(t), fp.get(t)) if x is not None]
        out[t] = sum(xs) / len(xs)
    edges = [home, LONG_RUN_HOME] + ([sag_home] if sag_home is not None else [])
    edge = sum(edges) / len(edges)
    return out, edge, {"sagarin": sag, "fpi": fp, "own": own}

# ---------- game odds ----------

def remaining_fraction(period, clock):
    try:
        m, s = (clock or "15:00").split(":")
        left = int(m) * 60 + float(s)
    except Exception:
        left = 0.0
    period = period or 1
    if period > 4:
        return 0.02
    return max(0.0, ((4 - period) * 900 + left) / 3600.0)


def pregame_margin(g, r, home_edge):
    """Expected home margin: the betting line when there is one, else the ratings."""
    if g.get("spread") is not None:
        return -g["spread"]
    return r[g["home"]] - r[g["away"]] + (0.0 if g.get("neutral") else home_edge)


def home_win_prob(g, r, home_edge):
    pre = pregame_margin(g, r, home_edge)
    if g["state"] == "in":
        frac = remaining_fraction(g.get("period"), g.get("clock"))
        lead = g["home_score"] - g["away_score"]
        sd = MARGIN_SD * math.sqrt(max(frac, 0.002))
        return phi((lead + pre * frac) / sd)
    return phi(pre / MARGIN_SD)

# ---------- seeding in a simulated season ----------

class SimTiebreaker(NE.Tiebreaker):
    """The real procedure with every record-based step; the points steps
    are skipped and the coin toss is random, so every tie resolves."""

    def __init__(self, recs, rng):
        super().__init__(recs, full_info=True)
        self.rng = rng

    def conf_rank(self, group):
        return NE.SKIP

    def all_rank(self, group):
        return NE.SKIP

    def net_common(self, group):
        return NE.SKIP

    def net_conf(self, group):
        return NE.SKIP

    def net_all(self, group):
        return NE.SKIP

    def net_td(self, group):
        return NE.SKIP

    def coin(self, group):
        return {t: self.rng.random() for t in group}


def seeds_of(tb, conf):
    """The seven seeds (team ids, seed 1 first) under a tiebreaker."""
    _, snap = NE.seed_conference(tb, conf)
    return snap["seeds"][:NE.PLAYOFF_SEEDS]

# ---------- simulation ----------

class Season:
    def __init__(self, teams, games, ratings, home_edge):
        self.teams = teams
        self.games = games
        self.r = ratings
        self.home = home_edge
        self.done = [g for g in games if g["outcome"] is not None]
        self.left = [g for g in games if g["outcome"] is None]
        self.base_outcomes = {g["id"]: g["outcome"] for g in self.done}
        self.scores = {g["id"]: (g["home_score"], g["away_score"]) for g in games if g["completed"]}
        self.base = NE.Records(teams, self.done, self.base_outcomes, self.scores)
        # Games with a known chance of their own (betting line or live
        # score) keep it in every simulated season; the rest also move with
        # that season's random strength shifts.
        self.fixed_p = {g["id"]: home_win_prob(g, ratings, home_edge) for g in self.left
                        if g["state"] == "in" or g.get("spread") is not None}
        self.margin = {g["id"]: pregame_margin(g, ratings, home_edge) for g in self.left}
        self.p = {g["id"]: self.fixed_p.get(g["id"], phi(self.margin[g["id"]] / MARGIN_SD)) for g in self.left}

    def play_game(self, g, shift, u_tie, u_win):
        p = self.fixed_p.get(g["id"])
        if p is None:
            p = phi((self.margin[g["id"]] + shift[g["home"]] - shift[g["away"]]) / MARGIN_SD)
        if g["state"] != "in" and u_tie < TIE_PROB:
            return "T"
        return "H" if u_win < p else "A"

    def playoff_game(self, home, away, shift, rng, neutral=False):
        m = self.r[home] + shift[home] - self.r[away] - shift[away] + (0.0 if neutral else self.home)
        return home if rng.random() < phi(m / MARGIN_SD) else away

    def run_playoffs(self, seeds, shift, rng):
        """seeds: {conf: [7 team ids]}. Returns (conference champions, Super Bowl winner)."""
        champs = {}
        for conf, s in seeds.items():
            seed_no = {t: i + 1 for i, t in enumerate(s)}
            alive = [s[0]] + [self.playoff_game(s[h - 1], s[a - 1], shift, rng) for h, a in ((2, 7), (3, 6), (4, 5))]
            # Re-seed: the top seed left hosts the lowest seed left.
            alive.sort(key=lambda t: seed_no[t])
            w1 = self.playoff_game(alive[0], alive[3], shift, rng)
            w2 = self.playoff_game(alive[1], alive[2], shift, rng)
            hi, lo = sorted((w1, w2), key=lambda t: seed_no[t])
            champs[conf] = self.playoff_game(hi, lo, shift, rng)
        a, n = champs["AFC"], champs["NFC"]
        return champs, self.playoff_game(a, n, shift, rng, neutral=True)

    def run(self, n=4000, seed=7, watch=()):
        """watch: ids of this week's unfinished games; for each, playoff and
        division-title odds are also counted separately by result (home win
        or not)."""
        # Fixed random slots: each game and each team draws from its own
        # stream, so in simulated season i a game always gets the same draws
        # no matter which other games have finished or started. Tiebreak coin
        # tosses and the playoffs use a stream of their own per season.
        teams = self.teams
        def stream(tag, k):
            r = random.Random(f"{seed}:{tag}")
            return array("d", (r.random() for _ in range(k)))
        slots = {g["id"]: stream("g" + str(g["id"]), 2 * n) for g in self.left}
        shifts = {}
        for t in teams:
            r = random.Random(f"{seed}:t{t}")
            shifts[t] = array("d", (r.gauss(0.0, RATING_SD) for _ in range(n)))
        make, div, top, conf_champ, sb, wins = Counter(), Counter(), Counter(), Counter(), Counter(), Counter()
        seed_count = defaultdict(Counter)
        wc_matchups = Counter()
        watch = [gid for gid in watch if any(g["id"] == gid for g in self.left)]
        cond = {gid: ({True: Counter(), False: Counter()}, {True: Counter(), False: Counter()}, Counter()) for gid in watch}
        for i in range(n):
            rng = random.Random(seed * 1000003 + i)
            shift = {t: shifts[t][i] for t in teams}
            outcomes = {g["id"]: self.play_game(g, shift, slots[g["id"]][2 * i], slots[g["id"]][2 * i + 1]) for g in self.left}
            recs = NE.Records(teams, self.left, outcomes, self.scores, base=self.base)
            tb = SimTiebreaker(recs, rng)
            seeds = {c: seeds_of(tb, c) for c in NE.CONFERENCES}
            field, div_winners = set(), set()
            for conf, s in seeds.items():
                for i, t in enumerate(s):
                    seed_count[t][i + 1] += 1
                    make[t] += 1
                    field.add(t)
                    if i < NE.DIVISION_SEEDS:
                        div[t] += 1
                        div_winners.add(t)
                top[s[0]] += 1
                for h, a in ((2, 7), (3, 6), (4, 5)):
                    wc_matchups[(s[h - 1], s[a - 1])] += 1
            for t in teams:
                w, l, ti = recs.wlt(t)
                wins[t] += w + 0.5 * ti
            champs, winner = self.run_playoffs(seeds, shift, rng)
            for t in champs.values():
                conf_champ[t] += 1
            sb[winner] += 1
            for gid, (by_result, div_result, n_result) in cond.items():
                hw = outcomes[gid] == "H"
                n_result[hw] += 1
                by_result[hw].update(field)
                div_result[hw].update(div_winners)
        pct = lambda c: {t: 100.0 * c.get(t, 0) / n for t in teams}
        swing = {}
        for gid, (by_result, div_result, n_result) in cond.items():
            nh, na = n_result[True], n_result[False]
            share = lambda c, k: {t: 100.0 * c.get(t, 0) / k for t in teams} if k else {}
            swing[gid] = {
                "home_win_pct": 100.0 * nh / n,
                "if_home": share(by_result[True], nh), "if_away": share(by_result[False], na),
                "div_if_home": share(div_result[True], nh), "div_if_away": share(div_result[False], na),
                "n_home": nh, "n_away": na,
            }
        return {
            "n": n, "make": pct(make), "div": pct(div), "top": pct(top),
            "conf": pct(conf_champ), "sb": pct(sb),
            "avg_wins": {t: wins[t] / n for t in teams},
            "seeds": {t: {k: 100.0 * v / n for k, v in seed_count[t].items()} for t in teams},
            "wc_matchups": {k: 100.0 * v / n for k, v in wc_matchups.items()},
            "swing": swing,
        }
