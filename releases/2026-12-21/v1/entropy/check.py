#!/usr/bin/env python3
"""Three-cell game. Exact rational enclosures and finite checks, standard library.

    python3 check.py
    python3 check.py 3/4 1/8 1/2 3
    python3 check.py 1/5 2/5 1/4 4 --bits 48 --fractions

The paper proves the reduction for arbitrary laws. This program checks particular
laws, plus rational upper and lower certificates for individual parameter sets.
It needs neither Lean nor a network connection. MIT, HopperLabs, 2026.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from typing import NamedTuple

ZERO, ONE = F(0), F(1)


def verify(ok, message):
    if not ok:
        raise ValueError(message)


def validate(p, q, r, k):
    verify(all(isinstance(t, F) for t in (p, q, r)), "use Fraction inputs")
    verify(0 < p and 0 < q and p + q < 1, "require p, q, 1-p-q positive")
    verify(0 <= r <= 1, "require 0 <= r <= 1")
    verify(type(k) is int and 2 <= k <= 64, "checker supports 2 to 64 draws")


class Atom(NamedTuple):
    weight: F
    x: F
    y: F


class Moments(NamedTuple):
    xx: F
    xy: F
    yy: F
    score: F


def inspect(law, p, q, r, k):
    """Check a law directly, using both principal minors and determinant.

    Cells are fair, always off, always on. A and B below are diagonal entries
    of r times the categorical covariance matrix minus the latent covariance.
    """
    validate(p, q, r, k)
    verify(law and all(isinstance(t, F) for atom in law for t in atom),
           "atoms must use exact fractions")
    verify(all(w >= 0 and x >= 0 and y >= 0 and x + y <= 1 for w, x, y in law),
           "atom is outside the probability triangle")
    verify(sum(w for w, _, _ in law) == 1, "incorrect total weight")
    verify(sum(w*x for w, x, y in law) == p and sum(w*y for w, x, y in law) == q,
           "incorrect marginal")
    xx = sum(w*x*x for w, x, y in law)
    xy = sum(w*x*y for w, x, y in law)
    yy = sum(w*y*y for w, x, y in law)
    A = r*p*(1-p) - (xx-p*p)
    B = r*q*(1-q) - (yy-q*q)
    C = -r*p*q - (xy-p*q)
    verify(A >= 0 and B >= 0 and A*B >= C*C, "maximal correlation exceeds cap")
    score = sum(w*((x+y)**k - y**k) for w, x, y in law)
    return Moments(xx, xy, yy, score)


def secant(a, b, k):
    """Value, partial a derivative, partial b derivative."""
    z, y = (a+b)**(k-1), b**(k-1)
    f = ((a+b)*z-b*y)/a
    return f, (k*z-f)/a, k*(z-y)/a


@dataclass(frozen=True)
class Bounds:
    lower: F
    upper: F
    law: tuple


def solve(p, q, r, k, bits=64):
    """Bracket the minimum by subgradients on the restricted interval.

    In the paper t decreases as v increases. All trial slopes give rational
    v, a, b and a rational subgradient, even at the clipping point. The law
    reported below realizes the upper bound, with no binary floating point.
    """
    validate(p, q, r, k)
    verify(type(bits) is int and 1 <= bits <= 192, "use 1 to 192 bisections")
    if r == 0:
        law = (Atom(ONE, p, q),)
        value = inspect(law, p, q, r, k).score
        return Bounds(value, value, law)
    alpha, limit = q/(1-p), (1-q)/p
    gamma, U = alpha*(limit-alpha), r*p*(1-p)

    def variance(t):
        return U*gamma / ((t-alpha)**2 + gamma)

    def tangent(t):
        v = variance(t)
        a, raw = p + v/p, q-t*v/p
        f, fa, fb = secant(a, max(raw, ZERO), k)
        slope = (t*t - alpha*limit)/(2*(t-alpha))
        m = fa - slope*fb
        if raw < 0:
            m = fa
        if raw == 0:
            # Clipping gives a kink. Choose zero if the two slopes straddle it.
            m = max(ZERO, min(m, fa))
        return v, p*f, m

    # t = limit is the smallest admissible v. A nonnegative subgradient
    # here certifies the endpoint. Otherwise bisect towards a minimum.
    left, right = alpha, limit
    if tangent(right)[2] >= 0:
        left = right
    else:
        for _ in range(bits):
            mid = (left+right)/2
            m = tangent(mid)[2]
            if m == 0:
                left = right = mid
                break
            if m > 0:
                left = mid
            else:
                right = mid
        verify(left == alpha or tangent(left)[2] >= 0, "left derivative sign")
        verify(tangent(right)[2] <= 0, "right derivative sign")

    v, value, m = tangent(right)
    verify(r*p*p*q/(1-q) <= v <= variance(left) <= U, "invalid bracket")
    # phi(u) >= phi(v)+m(u-v) throughout the bracket. Take the worse end.
    lower = max(ZERO, value+min(ZERO, m*(variance(left)-v)))
    w = min(v, p*q/right)
    a, b = p+w/p, q-right*w/p
    law = (Atom(p/a, a, b), Atom(1-p/a, ZERO, q+right*p))
    data = inspect(law, p, q, r, k)
    verify(lower <= data.score <= value, "certificate does not enclose score")
    verify(data.score <= ONE, "impossible score")
    return Bounds(lower, data.score, law)


def cubic(r):
    """Closed form on the example with p=3/4, q=1/8 and k=3."""
    a, b = F(3, 4) + F(3, 28)*r, (1-r)/8
    return F(3, 4)*(a*a+3*a*b+3*b*b)


def shortcut(r):
    """The legal two-atom example from the strict-gap theorem."""
    verify(isinstance(r, F) and 0 < r < 1, "use an interior rational cap")
    p, q = F(3, 4), F(1, 8)
    d = (1-r)/30
    t, G = F(7, 6)+d, F(28, 3)+16*d+12*d*d
    x, y = 1/(8*t), 6*r*t/G
    law = (Atom(y/(x+y), p+x, q-t*x), Atom(x/(x+y), p-y, q+t*y))
    data = inspect(law, p, q, r, 3)
    v = data.xx - p*p
    verify(v < r*p*p*q/(1-q), "variance not in the discarded interval")
    tilted = p*secant(data.xx/p, data.xy/p, 3)[0]
    verify(tilted < cubic(r) <= data.score, "missing strict gap")
    return tilted, cubic(r), data.score


def enumerate_words(x, y, k):
    """Sum the exact probabilities of the words worth a bit of entropy."""
    score = ZERO
    for word in product(range(3), repeat=k):
        if 0 in word and 2 not in word:
            w = ONE
            for letter in word:
                w *= (x, y, 1-x-y)[letter]
            score += w
    return score


def tests():
    pairs = [(F(3, 4), F(1, 8)), (F(1, 5), F(2, 5)), (F(1, 100), F(3, 5)),
             (F(1, 3), F(1, 3)), (F(5, 8), F(1, 4)), (F(1, 12), F(1, 8))]
    cases = 0
    for p, q in pairs:
        for k in (2, 3, 4, 7):
            previous = ONE
            for r in map(lambda j: F(j, 8), range(9)):
                result = solve(p, q, r, k)
                low, high = result.lower, result.upper
                verify(high - low < F(1, 10**14), "insufficient enclosure")
                verify(high <= previous, "score should decrease on this grid")
                previous = high
                if r == 0:
                    verify(low == high == (p+q)**k - q**k, "product case")
                if r == 1:
                    verify(low == high == p**k/(1-q)**(k-1), "uncapped case")
                if (p, q, k) == (F(3, 4), F(1, 8), 3):
                    verify(low == high == cubic(r), "closed form")
                if k <= 4:
                    actual = sum(w*enumerate_words(x, y, k) for w, x, y in result.law)
                    verify(actual == high, "direct word enumeration")
                cases += 1
    for i in range(1, 100):
        shortcut(F(i, 100))
    # Control cases must be rejected, including one law with correct means
    # and diagonal bounds whose cap fails only at the determinant.
    for law, p, q, r, reason in (
        ((Atom(ONE, ZERO, F(41, 40)),), F(3, 4), F(1, 8), ONE, "outside"),
        ((Atom(ONE, F(1, 2), F(1, 3)),), F(1, 3), F(1, 3), ONE, "marginal"),
        ((Atom(F(1, 2), F(1, 2), ZERO), Atom(F(1, 2), ZERO, F(1, 2))),
         F(1, 4), F(1, 4), F(1, 3), "exceeds")):
        try:
            inspect(law, p, q, r, 3)
        except ValueError as exc:
            verify(reason in str(exc), "wrong rejection reason")
        else:
            raise RuntimeError("accepted invalid law")
    # Cross-check the lower bounds against a family of three-atom laws
    # without solving the optimization again for each law.
    grid = [(F(i, 3), F(j, 3)) for i in range(4) for j in range(4-i)]
    cache, count = {}, 0
    for triple in combinations_with_replacement(grid, 3):
        law = tuple(Atom(F(1, 3), x, y) for x, y in triple)
        p = sum(w*x for w, x, y in law)
        q = sum(w*y for w, x, y in law)
        if not p*q*(1-p-q):
            continue
        for r in (F(1, 3), F(2, 3), ONE):
            try:
                trial = inspect(law, p, q, r, 3)
            except ValueError as exc:
                if "exceeds cap" in str(exc):
                    continue
                raise
            key = p, q, r
            if key not in cache:
                cache[key] = solve(p, q, r, 3, bits=36).lower
            verify(cache[key] <= trial.score, "three-atom control")
            count += 1
    verify(count > 0, "missing controls")
    print(f"Passed {cases} enclosures, 99 strict gaps, {count} three-atom comparisons,"
          " 3 rejection tests and word enumeration through four draws.")


def show(number, fractions):
    # Use Decimal to avoid lossy float conversion or the default digit limit
    # for very large numerators. Only this final display can involve rounding.
    if fractions:
        return f"{Decimal(number.numerator)}/{Decimal(number.denominator)}"
    with localcontext() as ctx:
        ctx.prec = 18
        return str(Decimal(number.numerator) / Decimal(number.denominator))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("params", nargs="*", metavar="PARAM")
    parser.add_argument("--bits", type=int, default=64, help="bisections (1 to 192)")
    parser.add_argument("--fractions", action="store_true", help="print exact fractions")
    args = parser.parse_args()
    if not args.params:
        tests()
        return
    if len(args.params) != 4:
        parser.error("supply p q r k, or no arguments for the tests")
    try:
        p, q, r = map(F, args.params[:3])
        k = int(args.params[3])
        answer = solve(p, q, r, k, bits=args.bits)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))

    def output(label, *numbers):
        print(label, *(show(n, args.fractions) for n in numbers))

    if not args.fractions:
        print("Rounded display. Use --fractions for the exact certificate.")
    output("Value enclosure (bits)", answer.lower, answer.upper)
    for atom in answer.law:
        output("Weight, fair, off, on", *atom, 1-atom.x-atom.y)
    if (p, q, k) == (F(3, 4), F(1, 8), 3) and 0 < r < 1:
        output("Tilted estimate, optimum, true trial score", *shortcut(r))


if __name__ == "__main__":
    main()
