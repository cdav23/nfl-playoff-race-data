#!/usr/bin/env python3
"""Live data for the NFL predictor: schedule, scores and betting lines
(ESPN), ESPN FPI with its own playoff odds, and Sagarin's ratings.
Stdlib only. Team ids, divisions and the tiebreak code come from
nfl-playoff-web's nfl_engine.py, which is loaded but never changed."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "nfl-playoff-web"))
import nfl_engine as NE  # noqa: E402

WEB = "https://site.web.api.espn.com/apis"
SAGARIN_URL = "http://sagarin.com/sports/nflsend.htm"


def get_json(url):
    return NE.fetch_json(url, timeout=40)

# ---------- schedule, scores, lines ----------

def parse_event(ev, week):
    g = NE._parse_event(ev, week)
    c = ev["competitions"][0]
    odds = (c.get("odds") or [{}])[0]
    spread = odds.get("spread")
    try:
        g["spread"] = float(spread) if spread not in (None, "") else None   # home line, negative = home favored
    except (TypeError, ValueError):
        g["spread"] = None
    g["neutral"] = bool(c.get("neutralSite"))
    g["venue"] = (c.get("venue") or {}).get("fullName", "")
    return g


def fetch_week(season, week):
    d = get_json(f"{NE.SITE_API}/scoreboard?dates={season}&seasontype=2&week={week}")
    return [parse_event(ev, week) for ev in d.get("events", [])]


def fetch_teams():
    teams = NE.fetch_teams()
    d = get_json(f"{NE.SITE_API}/teams")
    for entry in d["sports"][0]["leagues"][0]["teams"]:
        t = entry["team"]
        if t["id"] in teams:
            logos = t.get("logos") or []
            teams[t["id"]]["logo"] = logos[0]["href"] if logos else None
    return teams

# ---------- ESPN FPI ----------

def fetch_fpi(season):
    """FPI rating and rank plus ESPN's own playoff odds, by team id."""
    d = get_json(f"{WEB}/fitt/v3/sports/football/nfl/powerindex?region=us&lang=en&season={season}&limit=40")
    names = {c.get("name"): c.get("names") or [] for c in d.get("categories") or []}
    out = {}
    for t in d.get("teams", []):
        row = {}
        for cat in t.get("categories", []):
            for key, val in zip(names.get(cat.get("name"), []), cat.get("values", [])):
                row.setdefault(key, val)
        out[str(t["team"]["id"])] = {
            "fpi": _num(row.get("fpi")), "fpi_rank": _num(row.get("fpirank")),
            "playoff_pct": _num(row.get("probmakeplayoffs")), "div_pct": _num(row.get("probwindiv")),
            "sb_pct": _num(row.get("probwintitle")), "proj_w": _num(row.get("projectedw")),
            "rem_sos_rank": _num(row.get("sosremainingrank")),
        }
    return out


def _num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None

# ---------- Sagarin ----------

SAGARIN_LINE_RE = re.compile(r"^\s*(\d+)\s+(.+?)\s+=\s+([\-\d.]+)\s", re.M)
SAGARIN_NAMES = {"washington commanders": "washington redskins"}   # his page still uses the old name
SAGARIN_HOME_RE = re.compile(r"HOME ADVANTAGE=\[\s*([\-\d.]+)\s*\]")
SAGARIN_DATE_RE = re.compile(r"NFL \d{4} Ratings through results of ([^<\n]+)")


def fetch_sagarin(teams):
    """Sagarin rating by team id (matched on full team name), his home
    edge, and the date his ratings run through."""
    with NE.urllib.request.urlopen(NE.urllib.request.Request(SAGARIN_URL, headers={"User-Agent": NE.USER_AGENT}), timeout=40) as r:
        html = r.read().decode("utf-8", errors="replace").replace("\r", "")
    by_name = {}
    for _r, name, rating in SAGARIN_LINE_RE.findall(html):
        by_name.setdefault(name.strip().lower(), float(rating))
    key = lambda t: SAGARIN_NAMES.get(t["name"].lower(), t["name"].lower())
    out = {tid: by_name[key(t)] for tid, t in teams.items() if key(t) in by_name}
    m = SAGARIN_HOME_RE.search(html)
    d = SAGARIN_DATE_RE.search(html)
    return out, (float(m.group(1)) if m else 1.5), (d.group(1).strip() if d else "")
