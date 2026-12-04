"""Keep the last feed when a data source can't be reached.

run(main, keep=[...], marker=...) calls main(). If it stops on a network
error (timeout, refused, 4xx/5xx, a garbled reply), the run:
  - puts every file under `keep` back the way it was (so half-done state
    isn't saved),
  - records when the source went down in `marker`,
  - prints BUILD=0, so the workflow publishes nothing and the last feed
    stays up, and exits cleanly; the next run simply tries again.
Once the source has been down ALERT_MIN minutes the error is raised, so the
run fails and the failure email goes out. Any other error (a bug) fails
the run right away, as before.
"""
import http.client
import json
import socket
import time
import urllib.error
from pathlib import Path

ALERT_MIN = 60
NET_ERRORS = (urllib.error.URLError, http.client.HTTPException, ConnectionError,
              TimeoutError, socket.timeout, json.JSONDecodeError)


def _snapshot(dirs):
    snap = {}
    for d in dirs:
        d = Path(d)
        if d.exists():
            for p in d.rglob("*"):
                if p.is_file():
                    snap[p] = p.read_bytes()
    return snap


def _restore(dirs, snap):
    for d in dirs:
        d = Path(d)
        if d.exists():
            for p in d.rglob("*"):
                if p.is_file() and p not in snap:
                    p.unlink()
    for p, b in snap.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        if not p.exists() or p.read_bytes() != b:
            p.write_bytes(b)


def run(main, keep, marker):
    marker = Path(marker)
    snap = _snapshot(keep)
    try:
        main()
    except NET_ERRORS as e:
        _restore(keep, snap)
        now = time.time()
        try:
            down = json.loads(marker.read_text(encoding="utf-8"))
        except Exception:
            down = {}
        since = down.get("since", now)
        mins = (now - since) / 60
        marker.parent.mkdir(parents=True, exist_ok=True)
        marker.write_text(json.dumps({"since": since, "runs": down.get("runs", 0) + 1,
                                      "error": str(e)[:300]}, indent=1), encoding="utf-8")
        if mins >= ALERT_MIN:
            print(f"SOURCE DOWN {mins:.0f} min - failing so the alert goes out", flush=True)
            raise
        print(f"source unreachable ({e}); kept the last feed, down {mins:.0f} min", flush=True)
        print("BUILD=0", flush=True)
        return
    if marker.exists():
        print("source back after", json.loads(marker.read_text(encoding="utf-8")).get("runs", "?"), "failed run(s)", flush=True)
        marker.unlink()
