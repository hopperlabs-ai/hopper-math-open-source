> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x09).

# Jensen tests and positivity diagnostics

Two uses of precision enter a root test. Rational arithmetic can certify an approximating polynomial exactly. A separate enclosure is required for the passage to the analytic polynomial. We supply direct coefficient enclosures and sign certificates for the finite rectangle below. We isolate that enclosure in a sign test, give a low-degree control and audit the domain of the reported computations.

## 1. A certificate for moving coefficients

For real coefficients $\gamma_n$ put $J_{d,n}(x)=\sum_{j=0}^d {d\choose j}\gamma_{n+j}x^j$. For degree two with nonzero leading term, reality of both roots is equivalent to $\gamma_{n+1}^2\ge\gamma_n\gamma_{n+2}$ by the discriminant. Equality is unstable. The polynomial $(1+x)^2+\epsilon$ loses both real roots for every positive ε.

Let $P(x)=\sum a_jx^j$ have degree d, with rational approximations $b_j$ satisfying $|b_j-a_j|\le e_j$. Write $Q(x)=\sum b_jx^j$. Suppose $q_0<\cdots<q_d$ give alternating signs for Q and

$$
|Q(q_i)|>\sum_{j=0}^d e_j|q_i|^j.
$$

The triangle inequality transfers every sign to P. Each of the d open intervals has a root by continuity. Degree forces all d roots to be simple and real. The same certificate applies after a known positive scaling of the variable and a nonzero normalization, provided the errors refer to the transformed coefficients.

## 2. The experiment and its weakest link

W12 reports rational Sturm counts for the rectangle $1\le d\le16$, $0\le n\le20$, hence 336 cases. The calculation rounds transformed coefficients at denominator $10^{40}$ and tests margins at rational points. The rational test is meaningful even if the initial high-precision values are wrong. Rounding to the nearest numerator uses at most half a grid unit on the computed input. To use a full grid unit in the displayed test one still needs an enclosure of the preceding error within the other half. A count of working digits by itself gives no enclosure.

A reproducible check should save each coefficient interval, scale, rational bracket and sign margin. Recompute one case near the smallest margin with directed bounds and deliberately widen one interval until the test returns undecided. A failed test is compatible with real roots.

## 3. A direct certificate for the analytic polynomials

**Finite result.** With $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$ and $\gamma_j=j![t^{2j}]\xi(1/2+t)$, all 336 polynomials $J_{d,n}$ for $1\le d\le16$ and $0\le n\le20$ have d distinct negative real zeros. Here the computational input is the ball arithmetic of FLINT, via python-flint 0.9.0. The computation bypasses the trapezoidal approximation in W12.

**Earlier work.** That these polynomials have only real zeros is known, and for far more cases than the 336 treated here. Csordas, Norfolk and Varga (The Riemann hypothesis and the Turán inequalities, Trans. Amer. Math. Soc. 296 (1986), 521–541) and Dimitrov and Lucas (Higher order Turán inequalities for the Riemann ξ-function, Proc. Amer. Math. Soc. 139 (2011), 1013–1022) cover $d\le3$ for all n. Griffin, Ono, Rolen and Zagier (Jensen polynomials for the Riemann zeta function and other sequences, Proc. Natl. Acad. Sci. USA 116 (2019), 11103–11110, [arXiv:1902.07321](https://arxiv.org/abs/1902.07321)) cover $d\le8$ for all n, and every d once n is large enough. Chasse (Laguerre multiplier sequences and sector properties of entire functions, Complex Var. Elliptic Equ. 58 (2013), 875–885) covers $d\le2\times10^{17}$ for all n. Griffin, Ono, Rolen, Thorner, Tripp and Wagner (Jensen polynomials for the Riemann xi-function, Adv. Math. 397 (2022), Paper No. 108186, [arXiv:1910.01227](https://arxiv.org/abs/1910.01227), Corollary 1.3) cover $d\le9.36\times10^{20}$ and all $n\ge0$, with the same coefficients $\gamma_j$. The finite result above is therefore not a new case of real-rootedness. It is an independent recomputation of 336 known cases, with explicit sign points that anyone can recheck. The zeros are negative because the coefficients are positive. The sign points also show that the zeros are distinct. The results above are quoted only as statements that the zeros are real, and we do not claim that distinctness is new.

Expand the factors at $s=1/2+t$ through degree 72. The factors are regular there. The resulting balls for the 37 coefficients have positive lower endpoints. For each polynomial the file points.json lists an increasing sequence of d+1 integer numerators with common denominator $2^{40}$, ending at zero. At these exact dyadic arguments the sign of the polynomial is $(-1)^{d-i}$ at index i starting at zero. The sign test from §1 proves the assertion. In particular zero is the right endpoint of the last interval and cannot itself be a root.

**Search and verification.** Differentiating gives $J'_{d,n}=dJ_{d-1,n+1}$. Use approximate derivative roots to suggest interior test points and bisect the resulting intervals. Only the signs at the saved points enter the proof. For instance the degree-two test needs two positive endpoint values separated by one negative value. A badly approximated critical point simply fails to supply that sign.

The first program uses 960-bit ball arithmetic and Horner evaluation. A separate 1,152-bit pass computes the Taylor series using division by the exponential and evaluates the polynomial by direct powers. It checks all 336 point lists. Moving the last negative test argument to $-2^{-40}$ spoils the alternation in every case, and all 336 altered tests are rejected. The two programs share the underlying arithmetic library. Neither tests degrees or shifts outside the specified conclusion for the purpose of this certificate.

The X09 evidence folder contains interlace.py, points.json and check_points.py. The last program needs only the point file and the arithmetic library. No zero table, fitted coefficients or saved root estimates are inputs to verification.

## 4. Three finite domains

The first forty reported Li coefficients test forty inequalities. The H08 search for small positive quadratic forms depends on its trial space, basis scaling and precision. To compare it with M038, intersect the admissible parameter domains before optimizing and publish the rejected points with the successful points. For a symmetric matrix error E, the change of a unit-vector quadratic form is bounded by the operator norm of E. Positive values below that budget do not resolve the sign. None of these three finite domains covers an infinite criterion for the Riemann hypothesis.
