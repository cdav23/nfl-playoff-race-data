# nfl-playoff-race-data

Data feed for the **NFL Playoff Race** app on the Glance Developer Network.

- `model/nfl-predictor` runs 10,000 simulated seasons for playoff, division and No. 1 seed odds. Each game and each team uses its own fixed random numbers, so one result doesn't reshuffle unrelated odds.
- `model/nfl-playoff-web` runs the exact tiebreaker engine that finds this week's clinch and elimination scenarios.
- `model/build_feed.py` writes the feed. It builds when a game is live or has just changed state, and once each morning. Every run starts fresh, so the week's scenarios and the pre-kickoff odds are kept in `model/state` and `model/nfl-predictor/data`.

Feed (latest only, `feed` branch):
https://raw.githubusercontent.com/cdav23/nfl-playoff-race-data/feed/feed.json

Data: ESPN (scores, lines, FPI, win probability) and Sagarin ratings. These are in-house estimates, not official.
