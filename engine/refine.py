"""Finite labelled graph reachability by counterexample-guided feature discovery.

Each added bit must separate two nonempty parts of a single abstract block.
The new observable is suggested by the failed path. It need not be invariant.
The final proof is a closed union of blocks, checked directly on concrete edges.
"""
from collections import deque
from itertools import combinations
from json import dumps
from math import gcd


def _model(p):
    if type(p) is not dict or p.get("kind") != "finite":
        raise ValueError("expected a finite problem")
    if set(p) - {"kind", "states", "edges", "start", "goal", "max_rounds"}:
        raise ValueError("unexpected finite model fields")
    rows = p.get("states")
    if type(rows) is not dict or not rows:
        raise ValueError("states must be a nonempty object mapping labels to features")
    columns = None
    for name, row in rows.items():
        if type(name) is not str or type(row) is not dict or any(
                type(k) is not str or type(v) is not int for k, v in row.items()):
            raise ValueError("state names and feature names must be strings, values integers")
        if columns is None:
            columns = set(row)
        elif set(row) != columns:
            raise ValueError("states must share the same features")

    def labels(xs):
        if type(xs) is not list or any(type(x) is not str or x not in rows for x in xs):
            raise ValueError("expected a list of known string labels")
        return set(xs)

    start, goal = labels(p.get("start")), labels(p.get("goal"))
    edges = p.get("edges")
    limit = p.get("max_rounds", len(rows))
    if not start or type(edges) is not list or type(limit) is not int or limit < 0:
        raise ValueError("require nonempty starts, an edge list and a nonnegative round limit")
    adj = {x: set() for x in sorted(rows)}
    for pair in edges:
        labels(pair)
        if len(pair) != 2:
            raise ValueError("an edge is [source, destination]")
        adj[pair[0]].add(pair[1])
    return rows, start, goal, adj, limit


def _backtrack(predecessors, x):
    path = [x]
    for layer in reversed(predecessors):
        path.append(layer[path[-1]])
    return path[::-1]


def _abstract(colors, start, goal, adj):
    # Existential edges make this graph an overapproximation.
    cells = {}
    edges = {}
    for u, targets in adj.items():
        a = colors[u]
        cells.setdefault(a, set()).add(u)
        edges.setdefault(a, set()).update(colors[v] for v in targets)
    sources = {colors[u] for u in start}
    targets = {colors[u] for u in goal}
    todo = deque(sorted(sources))
    parent = dict.fromkeys(sources)
    while todo:
        a = todo.popleft()
        if a in targets:
            path = []
            while a is not None:
                path.append(a)
                a = parent[a]
            return cells, path[::-1], None
        for b in sorted(edges[a]):
            if b not in parent:
                parent[b] = a
                todo.append(b)
    return cells, None, set(parent)


def _concretize(path, cells, start, adj):
    """Match the full prefix, not just individual edges of the abstract path."""
    prefix = cells[path[0]] & start
    layers = []
    for i, block in enumerate(path[1:]):
        dest = cells[block]
        pred = {}
        for u in sorted(prefix):
            for v in adj[u] & dest:
                pred.setdefault(v, u)
        if not pred:
            sources = {s for s in cells[path[i]] if adj[s] & dest}
            # The abstract edge exists but none of its sources is in prefix.
            source = min(sources)
            return None, dict(index=i, prefix=sorted(prefix), next_sources=sorted(sources),
                              prefix_example=_backtrack(layers, min(prefix)),
                              edge_example=[source, min(adj[source] & dest)])
        prefix = set(pred)
        layers.append(pred)
    # Cells never mix goals and non-goals because the first bit is goal membership.
    return _backtrack(layers, min(prefix)), None


def _forms(rows, positive):
    """Project onto coordinates, pairs and directions learned from two samples."""
    cols = sorted(next(iter(rows.values())))
    def name(k):
        return k if k.isidentifier() else dumps(k)

    def scale(u, x):
        return x if u == 1 else f"{u}*{x}"

    for k in cols:
        yield name(k), {s: z[k] for s, z in rows.items()}
    for k, h in combinations(cols, 2):
        a, b = name(k), name(h)
        yield f"{a} - {b}", {s: z[k]-z[h] for s,z in rows.items()}
        yield f"{a} + {b}", {s: z[k]+z[h] for s,z in rows.items()}
        # An integer normal to the line through two distinct prefix values.
        x = rows[positive[0]]
        for s in positive[1:]:
            u, v = rows[s][h]-x[h], x[k]-rows[s][k]
            d = gcd(u, v)
            if not d:
                continue
            if u and v and abs(u) != abs(v):
                d = d if u > 0 else -d
                u, v = u // d, v // d
                op = "+" if v > 0 else "-"
                yield (f"{scale(u, a)} {op} {scale(abs(v), b)}",
                       {q: u*z[k]+v*z[h] for q,z in rows.items()})
            break


def _predicates(expr, values, positives, negatives):
    """Generate separators using observed extrema, equalities and residues."""
    p = {values[x] for x in positives}
    n = {values[x] for x in negatives}
    lo, hi = min(p), max(p)
    # All predicates must include every concrete prefix state.
    if lo == hi:
        yield "equality", f"{expr} = {lo}", lambda v: v == lo
    if len(n) == 1 and not (n & p):
        bad = min(n)
        yield "disequality", f"{expr} != {bad}", lambda v: v != bad
    yield "threshold", f"{expr} <= {hi}", lambda v: v <= hi
    yield "threshold", f"{expr} >= {lo}", lambda v: v >= lo
    if hi < min(n) - 1:
        cut1 = min(n)
        yield "threshold", f"{expr} < {cut1}", lambda v: v < cut1
    if lo > max(n) + 1:
        cut2 = max(n)
        yield "threshold", f"{expr} > {cut2}", lambda v: v > cut2
    g = gcd(*(v-lo for v in p))
    if g != 1:
        mods = [2,3,4,5,6,7,8]
        if g > 8:
            mods.append(g)
        for m in mods:
            if g % m == 0:
                yield "residue", f"({expr}) mod {m} = {lo%m}", lambda v, d=m: (v-lo)%d == 0


def _discover(rows, cut, start, goal, adj):
    """Prioritize a global proof, then a short separator for this particular cut."""
    pos, neg = cut["prefix"], set(cut["next_sources"])
    options = []
    seen = set()
    for expr, vals in _forms(rows, pos):
        for kind, text, test in _predicates(expr, vals, pos, neg):
            truth = frozenset(q for q,v in vals.items() if test(v))
            if truth in seen or neg <= truth:
                continue
            seen.add(truth)
            options.append((kind,text,truth))

    # Full separators can be globally useful even when many cuts are possible.
    full = [c for c in options if not neg.intersection(c[2])]
    if full:
        def score(item):
            _, text, truth = item
            invariant = (start <= truth and not (goal & truth)
                         and all(adj[q] <= truth for q in truth))
            return (not invariant, len(text))
        return min(full, key=score)
    # Combine weak separators: a greedy cover of all next-edge sources.
    remaining, terms, region = set(neg), [], set(rows)
    while remaining and options:
        _, text, truth = min(options, key=lambda x: (len(remaining & x[2]),len(x[1])))
        if remaining <= truth:
            break
        remaining.intersection_update(truth)
        terms.append(text)
        region.intersection_update(truth)
    if not remaining:
        return "conjunction", " and ".join(f"({t})" for t in terms), region
    return "membership", "state in " + dumps(pos,ensure_ascii=True), set(pos)


def solve(problem):
    """Return a JSON-compatible verdict and diagnostic refinement trace.

    max_rounds counts added bits. With zero, the initial quotient is still tested.
    With the default limit every finite input can be decided given sufficient resources.
    """
    rows, start, goal, adj, limit = _model(problem)
    colors = {x: ("1" if x in goal else "0") for x in adj}
    report = {"observables": ["in goal"], "rounds": [], "structural": 0, "fallback": 0}
    while True:
        cells, path, reached = _abstract(colors, start, goal, adj)
        event = {"blocks": len(cells), "abstract_path": path}
        report["rounds"].append(event)
        if path is None:
            closed = sorted(s for s in adj if colors[s] in reached)
            event.update(action="closed", reached=sorted(reached))
            return dict(report, verdict="IMPOSSIBLE", closed=closed)
        concrete, cut = _concretize(path,cells,start,adj)
        if concrete is not None:
            event.update(action="witness")
            return dict(report, verdict="POSSIBLE", path=concrete)
        event.update(cut=cut, reason="No state reached by this prefix can take the next abstract step.")
        if len(report["observables"]) - 1 >= limit:
            event.update(action="limit")
            return dict(report, verdict="UNKNOWN", reason="Refinement limit reached.")
        kind, text, truth = _discover(rows,cut,start,goal,adj)
        if not set(cut["prefix"]) <= truth or set(cut["next_sources"]) & truth:
            raise RuntimeError("The chosen predicate did not separate the conflicting states.")
        report["structural" if kind != "membership" else "fallback"] += 1
        report["observables"].append(text)
        event.update(action="refine", family=kind, predicate=text, true_on=sorted(truth))
        colors = {s: c + ("1" if s in truth else "0") for s,c in colors.items()}


def verify(problem, result):
    """Check concrete evidence only. Never trust or execute a trace or formula."""
    try:
        _, start, goal, adj, _ = _model(problem)
        if type(result) is not dict or result.get("verdict") not in ("POSSIBLE","IMPOSSIBLE"):
            return False
        pos = result["verdict"] == "POSSIBLE"
        cert = result.get("path" if pos else "closed")
        if type(cert) is not list or not cert or any(type(q) is not str or q not in adj for q in cert):
            return False
        if pos:
            return (cert[0] in start and cert[-1] in goal and
                    all(b in adj[a] for a,b in zip(cert,cert[1:])))
        region = set(cert)
        return start <= region and not (region & goal) and all(adj[q] <= region for q in region)
    except (TypeError, ValueError, KeyError):
        return False
