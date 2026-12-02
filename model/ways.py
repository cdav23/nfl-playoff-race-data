# Short scenario text: drops ways implied by a simpler one and factors out shared parts.
# segments() returns [(text, part)] where part is the condition the text stands for (None = joiner).
def _fmt(parts):
    own = [p for p in parts if p in ("WIN", "LOSS")]
    others = sorted(p for p in parts if p.endswith(" WIN") and p != "WIN")
    segs = []
    for p in own:
        if segs: segs.append((" + ", None))
        segs.append((p, p))
    if others:
        if segs: segs.append((" + ", None))
        for i, p in enumerate(others):
            if i: segs.append((" + ", None))
            segs.append((p[:-4], p))
        segs.append((" WIN", None))
    return segs

def _alts(sets):
    singles = [s for s in sets if len(s) == 1 and next(iter(s)).endswith(" WIN") and next(iter(s)) != "WIN"]
    rest = [s for s in sets if s not in singles]
    groups = [_fmt(s) for s in rest]
    if singles:
        ps = sorted(next(iter(s)) for s in singles)
        g = []
        for i, p in enumerate(ps):
            if i: g.append((" OR ", None))
            g.append((p[:-4], p))
        g.append((" WIN", None))
        groups.append(g)
    out = []
    for i, g in enumerate(groups):
        if i: out.append((" OR ", None))
        out += g
    return out

def segments(ways):
    sets = [frozenset(w.split(" + ")) for w in ways]
    sets = [s for s in sets if not any(o < s for o in sets)]
    sets = list(dict.fromkeys(sets))
    common = frozenset.intersection(*sets) if sets else frozenset()
    rem = [s - common for s in sets]
    if common and all(rem):
        return _fmt(common) + [(" + ", None)] + _alts(rem), len(sets)
    return _alts(sets), len(sets)

def condense(ways):
    segs, n = segments(ways)
    return "".join(t for t, _ in segs), n
