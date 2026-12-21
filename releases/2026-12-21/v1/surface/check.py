#!/usr/bin/env python3
"""Finite checks for Sharp density bounds for locally sparse surface maps.

HopperLabs, 2026. MIT. Python 3.9+ with the standard library.
Run python3 -IB check.py. No network, external graph software or input files.
These checks exercise examples and the periodic block. See the paper and
Lean proof for the universal statement.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
import json

THETA = {(2, 8, 8): "s", (2, 6, 10): "t", (4, 6, 8): "r", (4, 4, 10): "q"}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def pairs(ring):
    return zip(ring, ring[1:] + ring[:1])


def edge(u, v):
    return (min(u, v), max(u, v))


def subdivide(rims, weight):
    """Replace an edge on both incident face boundaries by the same chain."""
    vertex = {v: i for i, v in enumerate(sorted(set().union(*rims)))}
    fresh = len(vertex)
    chains = {}
    faces = []
    for rim in rims:
        face = []
        for u, v in pairs(rim):
            a, b = edge(u, v)
            if (a, b) not in chains:
                count = weight(a, b) - 1
                require(count >= 0, "empty chain")
                nodes = [vertex[a], *range(fresh, fresh + count), vertex[b]]
                chains[a, b], chains[b, a] = nodes, nodes[::-1]
                fresh += count
            face.extend(chains[u, v][:-1])
        faces.append(face)
    return faces


def polar():
    """A ten-sector sphere. U, R, V, L give one central quadrilateral."""
    rims = [[(row, i) for i in range(10)] for row in "PQ"]
    for i in range(10):
        j = (i - 1) % 10
        rims.append([(row, i) for row in "URVL"])
        for cap, tip in (("P", "U"), ("Q", "V")):
            rims.append([(cap, j), (cap, i), (tip, i), ("L", i), ("R", j), (tip, j)])
    return subdivide(rims, lambda a, b: 3 if a[1] == b[1] and
                     a[0] in "URVL" and b[0] in "URVL" else 1)


def dodecahedron():
    rims = [[(row, i) for i in range(5)] for row in "PQ"]
    for i in range(5):
        j = (i + 1) % 5
        rims.append([("P", i), ("P", j), ("X", j), ("Y", i), ("X", i)])
        rims.append([("Q", i), ("Q", j), ("Y", j), ("X", j), ("Y", i)])
    return subdivide(rims, lambda a, b: 2)


def prism():
    rims = [[0, 1, 2], [3, 4, 5]]
    for i in range(3):
        j = (i + 1) % 3
        rims.append([i, j, j + 3, i + 3])
    return subdivide(rims, lambda a, b: 4 if a // 3 == b // 3 else 1)


def truncated():
    pts = sorted({p for x in (-1, 1) for y in (-2, 2) for p in permutations((0, x, y))})
    facets = [[p for p in pts if p[i] == x] for i in range(3) for x in (-2, 2)]
    for i in (-1, 1):
        for j in (-1, 1):
            for k in (-1, 1):
                facets.append([p for p in pts if i*p[0] + j*p[1] + k*p[2] == 3])
    rims = []
    for facet in facets:
        ring = [facet.pop()]
        while facet:
            nxt = next(p for p in facet if sum((a-b)**2 for a, b in zip(p, ring[-1])) == 2)
            ring.append(nxt)
            facet.remove(nxt)
        require(sum((a-b)**2 for a, b in zip(ring[0], ring[-1])) == 2, "open facet")
        rims.append(ring)
    return subdivide(rims, lambda a, b: 2)


def strips(kind, k):
    """Alternate a six-edge path and a split lane between two terminals."""
    h, a, b = {"q": (2, 4, 4), "t": (2, 2, 6), "r": (1, 4, 6)}[kind]
    new = iter(range(2, 15*k+2))

    def path(x, y, length):
        return [x] + [next(new) for _ in range(length - 1)] + [y]

    def loop(x, y):
        return x[:-1] + y[:0:-1]

    plain = [path(0, 1, 6) for _ in range(k)]
    faces = []
    for i in range(k):
        x, y = next(new), next(new)
        head, tail = path(0, x, h)[:-1], path(y, 1, h)[1:]
        short, long = path(x, y, a), path(x, y, b)
        faces.extend([loop(short, long), loop(plain[i], head + short + tail),
                      loop(plain[(i+1) % k], head + long + tail)])
    return faces


def reached(adj, start):
    result = {start}
    todo = [start]
    for u in todo:
        for v in adj[u]:
            if v not in result:
                result.add(v)
                todo.append(v)
    return result


def sphere_graph(faces):
    """Check the face gluing, including the connected link at every vertex."""
    sides = Counter()
    graph = defaultdict(set)
    links = defaultdict(lambda: defaultdict(list))
    for face in faces:
        require(len(face) >= 6 and len(face) % 2 == 0 and len(set(face)) == len(face),
                "expected simple even face of length at least six")
        for i, (u, v) in enumerate(pairs(face)):
            w = face[i - 1]
            sides[edge(u, v)] += 1
            graph[u].add(v)
            graph[v].add(u)
            links[u][v].append(w)
            links[u][w].append(v)
    require(set(sides.values()) == {2}, "each edge needs two incident face sides")
    n, m = len(graph), len(sides)
    require(n - m + len(faces) == 2, "Euler characteristic")
    require(m > n and min(map(len, graph.values())) >= 2, "minimum degree or cycle")
    for u, row in graph.items():
        require(all(len(links[u][v]) == 2 for v in row), "link degree")
        require(reached(links[u], min(row)) == row, "split vertex link")
    color = {0: 0}
    todo = [0]
    for u in todo:
        for v in graph[u]:
            if v not in color:
                todo.append(v)
                color[v] = 1 - color[u]
            require(color[u] != color[v], "odd cycle")
    require(len(todo) == n, "disconnected graph")
    return graph


def cycles(graph, limit=17):
    """Use a least vertex and one orientation for each simple cycle."""
    def extend(path):
        for v in graph[path[-1]]:
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield frozenset(path), frozenset(edge(a, b) for a, b in pairs(path))
            elif v > path[0] and v not in path and len(path) < limit:
                yield from extend(path + [v])
    return [c for root in graph for c in extend([root])]


def analyze(faces):
    graph = sphere_graph(faces)
    n, m = len(graph), sum(map(len, graph.values())) // 2
    copies = {key: set() for key in THETA.values()}
    # Every support on <=17 vertices with two cycles gives a pair below.
    # The reported minimum 18 is certified by the existence of a pair
    # on 18 vertices too. Any unenumerated cycle has at least 18 vertices.
    span = n + 1
    for (a, e), (b, f) in combinations(cycles(graph), 2):
        size = len(a | b)
        if not a & b and size < span:
            seen = set(a)
            distance = 0
            while not seen & b:
                seen.update(set().union(*(graph[u] for u in seen)))
                distance += 1
            size += distance - 1
        span = min(span, size)
        # Two distinct simple cycles intersect in a linear forest. With
        # exactly one component and at least one edge, it is one path.
        overlap = len(e & f)
        if overlap and len(a & b) == overlap + 1:
            lengths = tuple(sorted((overlap, len(e)-overlap, len(f)-overlap)))
            if lengths in THETA:
                copies[THETA[lengths]].add(e | f)
    require(17 <= span <= 18, "two-cycle support outside test range")
    return (n, m, span, *(len(copies[key]) for key in "strq"))


def margin(row, alpha):
    n, m, _, s, t, r, _ = row
    B, C = max(0, F(3, 2) - alpha/6), max(0, 3 - 2*alpha/3)
    return (10*alpha-3)*n + s + B*t + C*r - (8*alpha-2)*m - 20*alpha


def sample(name, faces, expected):
    data = analyze(faces)
    require(data == expected, (name, data, expected))
    for a in map(F, (4, "17/4", "9/2", 5, 9, 15)):
        require(margin(data, a) >= 0, (name, "envelope", a))
    return dict(zip(["n", "m", "span", "s", "t", "r", "q"], data))


def test_examples():
    tests = [
        ("polar", polar(), (140, 170, 18, 0, 0, 0, 0)),
        ("dodecahedron", dodecahedron(), (50, 60, 17, 30, 0, 0, 0)),
        ("prism", prism(), (24, 27, 17, 0, 0, 6, 0)),
        ("truncated", truncated(), (60, 72, 17, 0, 24, 0, 0)),
    ]
    out = {}
    for name, faces, expected in tests:
        out[name] = sample(name, faces, expected)
        require(margin(expected, F(4)) == 0, (name, "missing equality at alpha=4"))
    for k in (1, 2, 3, 5):
        for kind in "qtr":
            counts = {i: 0 for i in "strq"}
            counts[kind] = k*k if kind == "q" else k*(2*k-1)
            expected = (15*k+2, 18*k, 17, *(counts[i] for i in "strq"))
            name = f"strip-{kind}-{k}"
            out[name] = sample(name, strips(kind, k), expected)
    # Negative controls. Removing a face must break the map. The same
    # coefficient 4 that works on the boundary fails if decreased.
    try:
        sphere_graph(polar()[1:])
    except ValueError as error:
        require("two incident" in str(error), error)
    else:
        raise ValueError("accepted missing face")
    require(margin(tests[0][2], F(3999, 1000)) < 0, "missed alpha counterexample")
    return out


def triangles():
    """The 56 triangle orbits of the planar construction in the paper.

    A point is (column, row, label). Addresses are never reduced modulo a
    period in a cycle search. Labels 20 to 27 are the square centres.
    """
    T = [(0, 0, i) for i in range(9)]
    B = [(0, 0, 9+i) for i in range(9)]
    H, I = (0, 0, 18), (0, 0, 19)
    for i in range(8):
        for u, v in pairs([T[i], T[i+1], B[i+1], B[i]]):
            yield u, v, (0, 0, 20+i)
        yield T[i], T[i+1], H
        yield B[i], B[i+1], I
    Cn, In, Dn = (0, 1, 17), (0, 1, 19), (0, 1, 9)
    De, Ee, Dne = (1, 0, 9), (1, 0, 0), (1, 1, 9)
    yield T[0], H, Cn
    yield H, T[8], Cn
    yield T[0], Cn, In
    yield T[0], In, Dn
    yield T[8], B[8], De
    yield T[8], De, Ee
    yield T[8], Ee, Dne
    yield T[8], Dne, Cn


def test_period():
    sides = defaultdict(list)
    links = defaultdict(lambda: defaultdict(set))
    for i, triangle in enumerate(triangles()):
        for (a, b, j), (c, d, k) in combinations(sorted(triangle), 2):
            sides[j, c-a, d-b, k].append((i, a, b))
        for x, y, k in triangle:
            u, v = [(a-x, b-y, j) for a, b, j in triangle if (a, b, j) != (x, y, k)]
            links[k][u].add(v)
            links[k][v].add(u)
    graph = defaultdict(list)
    shifts = Counter()
    weights = Counter()
    for (j, dx, dy, k), occurrences in sides.items():
        require(len(occurrences) == 2 and min(j, k) < 20, "edge incidence or centre")
        (u, a, b), (v, c, d) = occurrences
        weight = 3 if max(j, k) >= 20 else 1
        graph[u].append((v, a-c, b-d, weight))
        graph[v].append((u, c-a, d-b, weight))
        weights[weight] += 1
        shifts[dx, dy] += 1
    require(shifts == {(0, 0): 75, (1, 0): 3, (0, 1): 5, (1, 1): 1}, "tile seam")
    require(len(graph) == 56 and weights == {1: 52, 3: 32}, "tile counts")
    for i, row in graph.items():
        targets = {v[:3] for v in row}
        require(len(row) == len(targets) == 3 and (i, 0, 0) not in targets, "cubic dual")

    expected = Counter()
    for j, link in links.items():
        require(reached(link, min(link)) == set(link), "split link")
        require(all(len(row) == 2 for row in link.values()), "invalid link")
        length = sum(3 if max(j, k) >= 20 else 1 for x, y, k in link)
        require(length == (12 if j >= 20 else 10), "tile perimeter")
        expected[length, len(link)] += len(link)

    # Each simple cycle contributes once per cubic root, choosing one
    # orientation by ordering the neighbors of the root.
    found = Counter()
    for root in [(v, 0, 0) for v in graph]:
        def visit(path, cost):
            i, x, y = path[-1]
            for j, a, b, w in graph[i]:
                u = (j, x+a, y+b)
                if u == root and len(path) >= 3 and path[1] < path[-1] and cost+w <= 12:
                    found[cost+w, len(path)] += 1
                elif u not in path and cost+w < 12:
                    visit(path + [u], cost+w)
        visit([root], 0)
    require(expected == found == {(10, 6): 84, (10, 8): 32, (10, 10): 20, (12, 4): 32},
            "weighted short-cycle enumeration")
    n, m = len(graph)+2*weights[3], weights[1]+3*weights[3]
    require((n, m, len(links)) == (120, 148, 28) and 30*m == 37*n, "density")
    return {"vertices": n, "edges": m, "faces": len(links),
            "rooted_cycles": [[a, b, v] for (a, b), v in sorted(found.items())]}


if __name__ == "__main__":
    print(json.dumps({"sphere_examples": test_examples(), "period": test_period()},
                     indent=2, sort_keys=True))
