"""Check T26 directly in the full 96-cell report. Python 3.9+, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import product

# Each pattern is (X,Y,Z,T,H1,...,H6). Entries use increasing binary place value.
V = (0, 0, 1, 2, 3, 4, 5, 6)
H = (0, 1, 6, 26, 46, 29, 55, 60)
G = (-6, 5, 3, 1, -2, -3, -2, 4)
S = ((0,-1,-8,7), (-1,5,2,-3), (-1,2,0,2),
     (-1,-6,8,2), (-1,-2,2,4), (-8,7,7,7))


def bits(v, n):
    return tuple((v >> i) & 1 for i in range(n))


def table(sign):
    result = Counter()
    for v, h, g in zip(V, H, G):
        result[bits(v, 3) + (int(sign * g > 0),) + bits(h, 6)] += abs(g)
    return result


def loss(row):
    x, y, z, _, *h = row
    return 5*x + 9*y + 12*z - sum(
        t * (a + b*x + c*y + d*z) for t, (a, b, c, d) in zip(h, S)
    )


def column(row):
    return [int(row[i] == a and row[j] == b)
            for i, j, a, b in product(range(4), range(4, 10), range(2), range(2))]


def reduce_rows(matrix):
    """Exact rational row reduction with no assumptions about the pivot columns."""
    a = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        a[rank] = [x / a[rank][j] for x in a[rank]]
        for i, row in enumerate(a):
            if i != rank and row[j]:
                a[i] = [x - row[j]*y for x, y in zip(row, a[rank])]
        rank += 1
    return rank


def main():
    left, right = table(-1), table(1)
    assert sum(left.values()) == sum(right.values()) == 26 and not (left & right)
    # Loss is a sum of singleton and left-right pair terms, fixed by the report.
    # A zero total and nonnegativity exclude every positive-loss pattern.
    rows = list(product((0, 1), repeat=10))
    assert min(map(loss, rows)) == 0
    support = [r for r in rows if loss(r) == 0]
    assert len(support) == 16 and set(support) == set(left) | set(right)
    matrix = list(zip(*(column(r) for r in support)))
    delta = [right[r] - left[r] for r in support]
    assert len(matrix) == 96 and all(sum(x*y for x, y in zip(a, delta)) == 0 for a in matrix)
    rank = reduce_rows(matrix)
    assert rank == len(support) - 1
    # Every competitor is left + t * delta. A unit coordinate makes t integral.
    # A positive and a negative unit coordinate force 0 <= t <= 1.
    assert any(left[r] == 0 and right[r] == 1 for r in support)
    assert any(left[r] == 1 and right[r] == 0 for r in support)
    assert abs(left[(0,)*10] - right[(0,)*10]) == 6
    print("T26 passed. 1024 patterns, 16 allowed, rank 15 of 16 columns, "
          "two disjoint tables, 26 replacements, union-size gap 6.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
