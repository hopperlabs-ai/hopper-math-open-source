"""Exhaustive check of the two Fano families in the paper. Python 3.10+, standard library only.

    python3 check.py          both families; union-closure tested on every unordered pair of the
                              112-point family and, using the cyclic symmetry, on representatives
                              of every pair of the 84-point family
    python3 check.py --all    every unordered pair of both families

Sets are integers used as bit masks. Everything is counted from the finished union-closed family.
"""
import sys
from itertools import combinations

LINES = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]


def mask(points):
    return sum(1 << p for p in points)


def omissions(l, h, k):
    """The intersection-closed family of complements, exactly as defined in the paper."""
    block = [range(i * l, (i + 1) * l) for i in range(7)]
    small = [{mask(c) for u in range(k + 1) for c in combinations(b, u)} for b in block]
    rows = {(1 << 7 * l) - 1}
    for s in small:
        rows |= s
    for i, a, b in LINES:
        rows |= {mask(block[i]) | s | t for s in small[a] for t in small[b]
                 if (s | t).bit_count() <= h}
    return rows


def check(l, h, k, every_pair):
    n = 7 * l
    full = (1 << n) - 1
    r = n - l - h
    family = {full ^ o for o in omissions(l, h, k)}

    # The rotation of the seven blocks preserves the family, so one member of each
    # pair may be taken from a set of orbit representatives.
    turn = lambda s: ((s << l) | (s >> (n - l))) & full
    assert {turn(s) for s in family} == family
    if every_pair:
        first = None
        members = list(family)
        pairs = 0
        for i, a in enumerate(members):
            for b in members[i:]:
                assert a | b in family
            pairs += len(members) - i
    else:
        first, seen = [], set()
        for s in family:
            if s not in seen:
                first.append(s)
                for _ in range(7):
                    seen.add(s)
                    s = turn(s)
        for a in first:
            for b in family:
                assert a | b in family
        pairs = len(first) * len(family)

    # Rank profile of each point: how many members of each size contain it.
    total = [0] * (n + 1)
    inside = [[0] * (n + 1) for _ in range(n)]
    for s in family:
        size = s.bit_count()
        total[size] += 1
        for x in range(n):
            if s >> x & 1:
                inside[x][size] += 1
    profiles = {tuple(p) for p in inside}
    assert len(profiles) == 1            # every point has the same profile
    p = profiles.pop()
    left = [sum(p[c + 1:]) for c in range(n + 1)]
    right = [sum(total[c:]) - sum(p[c:]) for c in range(n + 1)]
    delta = [a - b for a, b in zip(left, right)]

    print(f"l={l} h={h} k={k}: n={n}, |F|={len(family)}, pairs tested={pairs}, closed under unions")
    print(f"  every point lies in {sum(p)} members")
    print(f"  r={r}: L_x(r)={left[r]}, R_x(r)={right[r]}, difference {delta[r]} at every point")
    print(f"  cutoffs with a strict loss: {[c for c in range(n + 1) if delta[c] < 0]}")
    print(f"  sizes: {[(c, t) for c, t in enumerate(total) if t]}")
    print(f"  difference at r=0: {delta[0]};  sum over r>=1: {sum(delta[1:])}")
    return delta[r]


if __name__ == "__main__":
    all_pairs = "--all" in sys.argv[1:]
    assert check(16, 2, 1, True) == -16
    assert check(12, 3, 2, all_pairs) == -48
    # The threshold in the theorem: l(l-15) for the h=2, k=1 family.
    for l in range(2, 21):
        n, rows = 7 * l, omissions(l, 2, 1)
        low = [o for o in rows if o.bit_count() < l + 2]
        top = [o for o in rows if o.bit_count() == l + 2]
        assert len(rows) == 7 * l * l + 21 * l + 9
        for x in range(n):
            b = sum(o >> x & 1 for o in low)
            t = sum(o >> x & 1 for o in top)
            assert t + 2 * b - len(low) == l * (l - 15)
    print("deficit l(l-15) confirmed at every point for l=2,...,20")
