#!/usr/bin/env python3
"""Finite checks for Higher Neumann modes on a circular annulus.

The verifier uses exact arithmetic. It does not invoke Lean, evaluate Lean code,
or assume that the certificate writer checked any of its proposed witnesses.
The analytic lemmas are in the paper and the accompanying Lean sources.

Copyright 2026 HopperLabs. SPDX-License-Identifier: MIT
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import zip_longest
from math import comb, factorial, isqrt
from pathlib import Path
import re
import sys


class Invalid(ValueError):
    """A proposed witness fails an arithmetic or structural check."""


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


# Polynomials have coefficients in ascending order.
def add(*polys):
    return [sum(terms) for terms in zip_longest(*polys, fillvalue=0)]


def scale(a, p):
    return [a * value for value in p]


def mul(p, q):
    product = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            product[i + j] += a * b
    return product


def derivative(p):
    return [i * p[i] for i in range(1, len(p))]


def value(p, x):
    total = 0
    for a in reversed(p):
        total = x * total + a
    return total


def integral(p, a, b):
    return sum(Q(c, i + 1) * (b**(i + 1) - a**(i + 1)) for i, c in enumerate(p))


def bernstein_min(p, a, b):
    """Smallest Bernstein coefficient on [a,b], a lower bound for p there."""
    n = len(p) - 1
    # The i-th column first gives the coefficients of p(a+(b-a)t).
    power = [sum(comb(j, i) * p[j] * a**(j - i) for j in range(i, n + 1))
             * (b - a)**i for i in range(n + 1)]
    return min(sum(power[i] * Q(comb(j, i), comb(n, i))
                   for i in range(j + 1)) for j in range(n + 1))


def half_radius():
    """Certificate for a non-minimizing second positive level at radius 1/2."""
    energy, left, split, right = Q(79, 2), Q(1, 2), Q(307, 400), Q(1)
    u = [-70, 710, -4012, 9824, -9872, 3424]
    v = [980, -6064, 13964, -14608, 6880, -1152]
    w = [50, -336, 988, -1624, 1600, -864, 192]
    for h, a, b, sign in ((u, left, split, 1), (v, split, right, -1)):
        hp = derivative(h)
        remainder = add(hp, scale(-1, [0] + derivative(hp)), scale(-energy, [0] + h))
        require(bernstein_min(h, a, b) >= 0, "negative radial generator")
        require(bernstein_min(scale(sign, hp), a, b) > 0, "singular radial flux")
        require(bernstein_min(remainder, a, b) >= 0, "radial lower bound")
    require(value(u, left) == value(v, right) == 0, "radial endpoint terms")
    wp = derivative(w)
    remainder = add(mul([25, 0, -energy], w), scale(-1, [0] + wp),
                    scale(-1, [0, 0] + derivative(wp)))
    require(bernstein_min(w, left, right) > 0, "angular denominator")
    # Elevate the degree-eight residual to degree ten before testing its sign.
    require(bernstein_min(remainder + [0, 0], left, right) >= 0, "angular lower bound")
    require(value(wp, left) == value(wp, right) == 0, "angular endpoint terms")
    # F(s) = s(13 - 6s). The factor s cancels the 1/s in the angular energy.
    factor = [13, -6]
    f = [0] + factor
    mass = integral([0] + mul(f, f), left, right)
    energy_f = integral([0] + add(mul(derivative(f), derivative(f)),
                                  scale(4, mul(factor, factor))), left, right)
    require(0 < energy_f <= Q(73, 10) * mass, "second-level upper test")
    surplus_second = 3 - Q(3, 16) * Q(73, 10)
    surplus_competitor = 9 - Q(3, 16) * energy
    gap = surplus_second - surplus_competitor
    require(gap > Q(1, 32), "gap at the middle radius")
    return gap


def bessel_bracket():
    """Alternating brackets for J'₂(x) / (x/2) at the two test points."""
    def t(m, y, n):
        return sum((-y)**i / (factorial(i) * factorial(i + m)) for i in range(n + 1))
    lower, upper = Q(9328363, 4000000), Q(9328364, 4000000)
    require(0 < lower < upper < Q(5, 2), "Bessel interval")
    require(t(2, lower, 11) - lower * t(3, lower, 10) > 0, "left Bessel sign")
    require(t(2, upper, 10) - upper * t(3, upper, 11) < 0, "right Bessel sign")
    # T₃ ≥ 1/6 - y/24 ≥ 1/16 and T₄ ≤ 1/24 on [0,5/2].
    require(-2 * Q(1, 16) + Q(5, 2) * Q(1, 24) < 0, "Bessel monotonicity")
    require(3 - (4 * lower - 248 * Q(1, 10)**4) * Q(99, 400) < Q(7, 10),
            "small-hole margin")
    return 3 - upper, 3 - lower


def algebraic_margins():
    def ground(m):
        return Q(2 * m * (m + 1) * (m + 3) * (3 * m + 4), (m + 2) * (5 * m + 6))
    caps = [ground(1), ground(2), ground(2), Q(14704, 833),
            Q(14704, 833), Q(383, 16), ground(4)]
    for k, cap in enumerate(caps, start=2):
        gap = 4 * k - cap
        require(gap > 0 and gap**2 > Q(21, 20)**2 * k, f"low rank {k}")
    rho = Q(25, 26)
    for k in range(4, 199):
        require(Q((k + 1)**2, 4) * (1 / rho - rho) <= 4 * (k - 3), f"thin rank {k}")
    require(10000 * (Q(40, 39) - Q(39, 40)) < 4 * 196, "thin rank 199, small area")
    require(Q(17, 20)**2 * 199 > (12 - Q(4, 40))**2, "thin rank 199, large area")
    require(Q(17, 20)**2 * 200 > 12**2, "thin tail")


# These are the [7/6] and [7/8] one-sided rational approximations to atan.
# They are evaluated at x or 1/x, whichever is at most 1.
HI = ((135135, 173250, 53487, 2304), (135135, 218295, 99225, 11025))
LO = ((2027025, 3108105, 1327095, 136431), (2027025, 3783780, 2182950, 396900, 11025))
S = 10**7
PI_LO, PI_HI = 31415926, 31415927


def check_angles():
    for (num, den), sign, degree in ((HI, 1, 14), (LO, -1, 16)):
        p = [x for a in num for x in (0, a)]
        q = [x for b in den for x in (b, 0)][:-1]
        derivative_numerator = add(mul(derivative(p), q), scale(-1, mul(p, derivative(q))))
        difference = add(mul([1, 0, 1], derivative_numerator), scale(-1, mul(q, q)))
        require({i for i, c in enumerate(difference) if c} == {degree}
                and sign * difference[degree] > 0, "arctangent derivative")
    # Machin's identity with alternating remainder bounds.
    def partial(x, n):
        return sum((-1)**i * x**(2 * i + 1) / (2 * i + 1) for i in range(n + 1))
    a, b = Q(1, 5), Q(1, 239)
    require(PI_LO < S * (16 * partial(a, 9) - 4 * partial(b, 4)), "lower pi")
    require(PI_HI > S * (16 * partial(a, 8) - 4 * partial(b, 5)), "upper pi")


def action_bound(t, m, lower):
    """Rational enclosure of t − mS atan(t/(mS)), as numerator and denominator."""
    b = m * S
    if not b:
        return t, 1
    invert = t > b
    x, y = (b, t) if invert else (t, b)
    num, den = HI if lower != invert else LO
    a, c = x * x, y * y
    powers = [1, a, a*a, a*a*a, a*a*a*a]
    # Clear the common denominator of polynomials in x²/y².
    def homogenize(coeff):
        acc = 0
        for i, entry in enumerate(coeff):
            acc = c * acc + entry * powers[i]
        return acc
    p = x * homogenize(num) * (c if len(num) < len(den) else 1)
    q = y * homogenize(den)
    if invert:
        # atan(t/b) = pi/2 − atan(b/t).
        return (2 * t - m * (PI_HI if lower else PI_LO)) * q + 2 * b * p, 2 * q
    return t * q - b * p, q


def phase(c, endpoint, j, m, outer, inner):
    require(outer**2 + (m*S)**2 <= endpoint**2 + c, "outer radical")
    require(inner**2 + (m*S)**2 >= endpoint**2, "inner radical")
    p, q = action_bound(outer, m, True)
    r, s = action_bound(inner, m, False)
    require(4 * (p * s - q * r) >= (4*j + 1) * PI_HI * q * s, "phase margin")


def trial(c, u, h, z, j, m):
    # u ≤ μS, K(u)S ≤ h and (K−μ)S ≥ z.
    if j == 0:
        k2 = u*u + c
        require((m*S)**4 < u*u*k2 or
                2*m*(m+1)*(m+3)*(3*m+4)*S*S < (m+2)*(5*m+6)*k2,
                "ground trial")
    elif j == 1:
        x = (h + u)**2
        y = (85*x - 28*(h - u)**2) * z*z
        if m == 0:
            require(840*x*S*S < y, "radial trial")
        else:
            require((u*u - (m*S)**2) * y > 840*x*S*S*u*u, "excited trial")
    elif j == 2:
        require(h <= 3*u and (u*u - (m*S)**2) * z*z > 45*u*u*S*S, "third row")
    else:
        raise Invalid("trial above row 2")


def scaled_target(k):
    if k == 7:
        return 49*S*S // 2
    if 9 <= k <= 22:
        return 4*(k - 1)*S*S
    ceiling = 1 + isqrt(256*k - 1)
    return 4*k*S*S - 17*ceiling*(S*S // 320)


def leaf(k, c, u, line):
    match = re.fullmatch(r'  ⟨([0-9]+),([0-9]+),([0-9]+),\[(.+)\]⟩,?', line)
    require(match, "malformed leaf")
    v, h, z = map(int, match.groups()[:3])
    require(v >= u and h*h >= u*u + c and z > 0 and z*(z + 2*v) <= c, "cell geometry")
    modes = phases = trials = 0
    for j, field in enumerate(match.group(4).split(', ')):
        words = field.split()
        require(len(words) in (2, 6) and all(w.isascii() and w.isdigit() for w in words[1:]),
                "malformed row")
        m, *w = map(int, words[1:])
        if words[0] == '.trial' and not w:
            trial(c, u, h, z, j, m)
            trials += 1
        elif words[0] == '.phase' and len(w) == 4:
            phase(c, u, j, m, *w[:2])
            phase(c, v, j, m, *w[2:])
            phases += 1
        else:
            raise Invalid("unknown row")
        modes += 2*m + 1
    require(modes > k, "insufficient multiplicity")
    return v, phases, trials


def replay(path):
    # Treat the list literals as data. Lean checks their role in the formal proof.
    k, cells, phases, trials = 2, 0, 0, 0
    current = False
    with path.open(encoding='utf-8') as lines:
        for lineno, raw in enumerate(lines, 1):
            line = raw.rstrip('\n')
            if line.startswith('⟨'):
                require(not current, "nested item")
                match = re.fullmatch(r'⟨([0-9]+),([0-9]+),\[', line)
                require(match and k <= 1030, "malformed rank")
                c, a = map(int, match.groups())
                require(c == scaled_target(k) and a == 1 + isqrt(256*k - 1), "wrong target")
                current, u = True, 0
            elif current:
                if line in (']⟩', ']⟩,'):
                    require(u*u + c > (64*S)**2, f"missing final interval at rank {k}")
                    k, current = k + 1, False
                    continue
                try:
                    u, p, t = leaf(k, c, u, line)
                except Invalid as error:
                    raise Invalid(f"rank {k}, line {lineno}, {error}") from error
                phases += p
                trials += t
                cells += 1
    require(not current and k == 1031, "incomplete certificate")
    return k - 2, cells, phases, trials


def negative_controls():
    c = scaled_target(2)
    for call, args in [
        (leaf, (2, c, 0, '  ⟨639470240,26034833,529760,[.trial 0]⟩')),
        (leaf, (2, c, 0, '  ⟨639470240,26034833,600000,[.trial 1]⟩')),
        (phase, (scaled_target(10), 0, 1, 1, 0, 0)),
        (phase, (scaled_target(10), 0, 1, 1, 10**12, 0)),
    ]:
        try:
            call(*args)
        except Invalid:
            continue
        raise Invalid("a deliberately broken witness was accepted")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path,
                        default=Path(__file__).resolve().parent / 'lean' / 'CheckedTable.lean')
    parser.add_argument('--quick', action='store_true', help='omit the Lean data table')
    args = parser.parse_args()
    gap = half_radius()
    low, high = bessel_bracket()
    algebraic_margins()
    check_angles()
    negative_controls()
    print(f"Half-radius surplus difference ≥ {gap} > 1/32")
    print(f"Limit enclosed strictly between {low} and {high}")
    print("Low ranks, thin annuli, angle bounds and four negative controls passed.")
    if not args.quick:
        ranks, cells, phases, trials = replay(args.table)
        print(f"{ranks} ranks, {cells} cells, {phases} phase rows, {trials} trial rows passed.")
    print("This finite audit does not verify the analytic lemmas or run the Lean kernel.")


if __name__ == '__main__':
    try:
        main()
    except (Invalid, OSError) as exc:
        sys.exit(f"Check failed: {exc}")
