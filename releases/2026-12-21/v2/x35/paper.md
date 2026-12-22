> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-19.md#x35).

# A half-range of actual periods from eleven binary sites

For a sequence with an eventual quasipolynomial law, a genuine pole at a primitive root of order d forces every such period to be divisible by d. Indeed, summing polynomials on residue classes of period p gives a denominator dividing a power of 1−zᵖ. Finite exceptions add only a polynomial. This makes noncancellation the key test in the mixed-site calculation. An exact period also needs an upper bound.

## A half-range of actual periods from eleven binary sites


At each of $n$ sites take either the diagonal torus or the full group $\mathrm{SL}_2(\mathbb C)$. Let $H$ be the set of full-group sites, and $P_{n,H}$ the least eventual quasiperiod in $k$ of the dimension of invariants of degree $2k$ on $(\mathbb C^2)^{\otimes n}$.

**Claim.** For every $n\ge11$ and every $H$,
\[
 \operatorname{lcm}\bigl(1,\ldots,\lfloor(n-1)/2\rfloor\bigr)\mid P_{n,H}.
\]
For example at 17 sites this forces a factor 8 as well as 3, 5 and 7. It gives no exact value of the period.

This combines the mixed-group transfer proof §§2–5 of Proof Synthesis, the leading-point formulation of the local reader, the primitive-frequency argument §2 of the packing reader, and the mixed-moment argument §§4–5 from Discovery. The other half-range proof is independent of the mixed-moment step. Proof Synthesis also suggested treating eleven sites separately. I use the two-layer family itself to bound the loss at the leading points there. The new estimates below take the packing argument all the way up to the largest proper order. They include the extra factor available at powers of two and allow two order-two letters in the mixed moment. All inputs are pinned in the arithmetic checks.

## 1. The leading points

Fix a prime power $q=p^a\ge3$ with $n\ge 2q+1$, and take $\zeta$ primitive of order $2q$. Divisibility by 2 follows by taking 4. Use
\[
 B_m=4^{-m}\binom{2m}{m},\qquad C_{m,d}=4^{-m}\sum_{j\in\mathbb Z}\binom{2m}{m+jd},\qquad
 W_q=C_{q,q}=B_q+2/4^q .
\]
Out-of-range binomials are zero. Call $A(x)$ the sign words $\epsilon$ with $\zeta x^\epsilon=1$. Balance means a strictly positive distribution of mean zero. Let $M$ be the largest size of a balanced subset of any fiber and $\rho=M/2^n$. A balanced set of full rank allows all extra words in its fiber to be included, since its positive cone is the full space. Such points are torsion by taking $n$ independent equations. Write $f_x$ for the number of sites in $H$ with $x_i^2=1$. A leading point maximizes
\[
 D_x=|A(x)|-n-2 f_x
\]
over spanning balanced fibers. We use the cited transfer result in precisely this form. If at each leading point there is a nonempty proper coordinate flip preserving the character on every word, and all leading sizes agree modulo four, then the scalar series has a pole at $\zeta$ and $q\mid P_{n,H}$. Indeed the flip pairs inactive antipodal pairs of equal real sign, and the size congruence makes the remaining phases agree. The local nonzero terms and the bound away from these points are in the cited transfer proof.

Take $2q-1$ entries equal to $\zeta$ and the rest one. The two layers on the first entries have $q-1$ and $2q-1$ plus signs. Give the all-plus word probability $1/(2q)$ and distribute the rest uniformly on the other layer, with independent fair padding. This balances the whole fiber. Layer exchanges and the all-plus word show full span. Its density is $W_q$, and its padding can be placed to incur only $f_0=\max(0,|H|-(2q-1))$ central full-group sites. Thus at every leading point
\[
  |A(x)|\ge M-2n,\qquad
  |A(x)|\ge 2^n W_q-2(f_0-f_x).                                     \qquad(\text{1})
\]
The first inequality uses the rank argument of the transfer proof, which shows that the maximum $M$ is attained in full rank.

Project all coordinates and the target to their common $p$-primary factor. Denote the projected coordinates by $z_i$, the target by $\xi$, the orders of the squares by $d_i$, and the larger fiber by $A'$. The squared target retains order $q$. The target equivalence of §2 of the transfer proof, or an adjustment of one sign, gives the same upper bound $\rho$. With $\delta=2n/2^n$,
\[
 \rho\ge \rho'=|A'|/2^n\ge\rho-\delta\ge W_q-\delta>1/(3\sqrt q).
\]
Indeed $B_q\ge 1/(2\sqrt q)$ by the central binomial recurrence and $\delta\sqrt{n/2}<1/10$ at 11 and decreasing. Also $2^n W_q>10n$ since $2^n/(2\sqrt{n/2})>10n$ at 11 and the ratio increases. Thus fewer than one quarter of the projected words were missing before projection.

Suppose a leading point lacks two independent proper flips preserving the character on the whole cube. A projected order-one sign lifts by a surviving pair. With at least three projected signs of order two, any two have all four assignments equally frequent by toggling a third sign along with one of them. Reversing that pair has $|A'|/4$ orbits with equal signs and as many with opposite signs. An orbit survives in each family, forcing $x_i^2 x_j^2=x_i^2/x_j^2=1$. The pair flip therefore lifts on the whole cube. Two such flips sharing one index are independent. Consequently there is at most one order one and there are at most two orders two.

## 2. Packing at every proper order

Assume $q\ge7$. For every power of $p$ with $2<d<q$, fewer than $3(d-1)$ positions have orders in $(2,d]$. Suppose otherwise at the least such $d$. Interleave the first $3(d-1)$ of those positions in increasing order into three blocks $K,I,J$ of size $d-1$ each. Each block's $j$-th order exceeds $j$ by minimality. Its products fill a coset of $\mu_d$, because a multiplier of order greater than $j$ cannot preserve a set of size $j$. Write $u=n-3(d-1)$ and $E_0$ for the projection of the fiber on the outside signs. Then $|E_0|\ge2^u\rho'$.

Here are the quantitative details of the packing reader's argument. Fix the product on $K$ to the $t$-th value of its coset and twist the outside entries by $d$-th roots indexed by a vector $b$. The density $D(t,b)$ of the remaining fiber is at most $\rho$. The new squared target still has order $q$, since $d\mid q/p$. The outside projection is unchanged. Given a balanced law there, choose the product on $I$ uniformly on its coset, the required complement on $J$, then uniform strings conditional on their respective products. Both cosets are inversion invariant and both product marginals uniform. This balances the blocks with full support, and free signs pad the discarded positions.

The fair probabilities of the $K$-products are at least $2^{-(d-1)}$, and averaging $D(t,0)$ with those probabilities gives $\rho'$. The unweighted sum in $t$ is twist invariant. Hence for $\omega=\exp(2\pi i/d)$ and every unit $m\bmod d$,
\[
 \left|\sum_t \omega^{mt}D(t,b)\right|\le\sum_t(\rho-D(t,0))
       \le 2^{d-1}\delta .                                             \qquad(\text{2})
\]
Expanding the coefficient by outside words gives
\[
 2^{-u}\prod_{i\in I\cup J}|\operatorname{Re} z_i^m|
 \left|\sum_{\epsilon\in E_0}\gamma_\epsilon^m\omega^{-m b\cdot\epsilon}\right|
\]
in absolute value, where $\gamma_\epsilon$ is the required relative product at zero twist. Distinct signs give distinct frequencies since $d>2$. For fixed $m$, orthogonality therefore gives some $b$ with the last absolute value at least $\sqrt{|E_0|}$.

The geometric mean over units $m$ of each $2|\operatorname{Re} z_i^m|=|1+z_i^{2m}|$ is $|\Phi_{d_i}(-1)|^{1/\varphi(d_i)}$. This follows by listing primitive roots with equal multiplicities. For odd prime powers this is one. For powers of two greater than two it is $2^{1/\varphi(d_i)}\ge 2^{2/d}$. There is accordingly one common $m$ with the cosine product at least $2^{-2(d-1)}G$, where
\[
 G=1\quad(p\text{ odd}),\qquad G=2^{4(d-1)/d}\ge8\quad(p=2).
\]
Substitution in (2) and $n=u+3(d-1)$ give
\[
                  |E_0|\le 4n^2/G^2.                                  \qquad(\text{3})
\]

For fixed $q,d$ the ratio $2^u/n^2$ increases in $n$ and $W_q-\delta$ increases too. Test (3) at $n=2q+1$.

* For odd $p$ the existence of $d$ forces $q\ge9$ and $u\ge q+4$. At 9 the lower bound is $2^{13}(W_9-38/2^{19})=48603/32>4\cdot19^2$. For $q\ge11$ one has $2^{q+4}/(3\sqrt q)>4(2q+1)^2$. The ratio increases since its squared step factor $4q(2q+1)^4/((q+1)(2q+3)^4)$ exceeds one already at 11 and increases.
* For $p=2$ one has $q\ge8$ and $u\ge q/2+4$. Here $2^{q/2+4}/(3\sqrt q)>(2q+1)^2/16$. Start at 8 and increase $q$ by two. The squared step factor is $4q(2q+1)^4/((q+2)(2q+5)^4)>1$.

Both contradict (3), completing the packing bound.

## 3. Every small order costs enough density

Add a fair sign on the projected target, since negation identifies its two fibers. For each of the $n+1$ entries $v$ set $g_v(j)=|\operatorname{Re}(v^j)|$, with $j$ uniform over a common period. Fourier inversion bounds $\rho'$ by the expectation of their product. A factor with square of order $d$ has even moment $\mathbb E g_v^{2m}=C_{m,d}$ by expansion. This is nonincreasing in $d$ by comparison of binomial terms for each fixed offset multiplier.

Call the orders in $[2,q)$ small, and the orders at least $q$ large. There are at least $2q+1$ nontrivial factors including the target, by §1. If $p$ is odd the number of small orders is less than $q$, by §2 or absence of a proper nontrivial order. If $p=2$ at most two have order two and at most $3q/2-4$ more have orders in $(2,q)$. Thus we can retain exactly $2q$ factors including all small ones and the target.

For a small order $d$ put $e=q/d$, $s_d=2(e-1)$ and $t_d=2q-s_d\ge2(d-1)$. The sum $\beta$ of $1/t_d$ over small positions is strictly less than one. For odd $p$ use $t_d\ge q+2$ and the count above. For $p=2$ use
\[
              \beta\le \frac2{q+2}+\frac{3q/2-4}{3q/2+2}<1.
\]
Given any small factor $f$ and large factor $g$ of square order $D$, condition on $j$ modulo $d$. The conditional mean of $g^{s_d}$ is $B_{e-1}$ because $D/d\ge e$ and only the constant term survives. The factor $f$ is fixed. Hence
\[
        \mathbb E f^{t_d}g^{s_d}\le B_{d-1}B_{e-1}\le 1/(2\sqrt q).
\]
The second bound follows from the decrease of $\sqrt{m+1}B_m$ for $m\ge1$. If $G_0$ is the geometric mean of the $\ell$ retained large factors, the product is
\[
 G_0^\ell\prod_i f_i=(G_0^{2q})^{1-\beta}
                   \prod_i(f_i^{t_{d_i}}G_0^{s_{d_i}})^{1/t_{d_i}}.
\]
Weighted arithmetic–geometric mean, then ordinary arithmetic–geometric mean on the large factors for each exponent, give
\[
       \rho'\le(1-\beta) W_q+\frac{\beta}{2\sqrt q}.
\]
If any small order occurs then $\beta\ge1/(2q)$. Since $\sqrt q B_q$ increases and $\sqrt7 B_7>11/20$, the loss from $W_q$ exceeds $1/(40q\sqrt q)>(2q+1)/4^q\ge\delta$.

With no small order retain $2q+1$ large factors. By Hölder and $x^{2q+1}\le(x^{2q}+x^{2q+2})/2$ on $[0,1]$,
\[
 W_q-\rho'\ \ge\ \frac{C_{q,q}-C_{q+1,q}}2
      =\frac{B_q}{4(q+1)}-\frac{q-1}{2\cdot 4^q}
      >\frac{2q+1}{4^q}.
\]
For the last inequality use $4^q>4(q+1)(5q+1)\sqrt q$. This and $4^q>40q(2q+1)\sqrt q$ both hold at 7, and the right sides grow by factors at most $(8/7)^{5/2}<4$. Both cases contradict the lower bound in §1.

## 4. Three small powers

For $q=3,4,5$ no proper primary order lies strictly between 2 and $q$. At $n\ge12$ we can retain 12, 10, 12 large factors respectively, including the target. The gaps $W_q-C_{m,q}$ for $m=6,5,6$ are respectively $21/2048,1/64,17/1024$. All exceed $24/4096\ge\delta$.

At $n=11$ retain 11, 9, 11 factors respectively. Use the mean of the two neighboring even moments as above. The resulting lower bounds on the gaps in units of $2^{-11}$ are $41/2,16,17$. By (1) the allowed losses in the same units are at most $2(11-2q+1)$, namely $12,8,4$. This again gives strict contradictions.

Thus every leading point admits two independent proper flips. Together they act freely in orbits of size four on its words. The leading sizes are all divisible by four, so transfer gives the claimed divisibility for each prime power. Taking their least common multiple finishes the argument.

## Verification scope

The standalone arithmetic check verifies the endpoint comparisons in §2, both induction steps, the six gaps of §4 and the initial bounds of §3. It also tests the mixed and spare-factor estimates for every integer $7\le q\le128$ and every proper divisor at least two. The proof uses induction for the unbounded range. This is a written argument conditional on the cited transfer work. No formal verification, exact-period determination or priority claim is attached.

Run in this directory with the pinned private inputs available.

## A comparison at six and eight sites

The small-site calculations use the index k for degree 2k throughout. In the six-site study the candidate least periods for one through six sites are 1, 1, 2, 6, 60 and 2,520. The independent orbit check reproduces the finite data behind those values. At eight sites the finite test covers 203,481 cases, three qualifying types and 45,875,200 leading points. The nine determinant tests modulo 19 are nonzero. Both saved calculations reproduce in this edition.

If the analytic transfer gives poles at primitive ninth and fourth roots, the period is divisible by both orders and hence by 36. This is only a divisibility statement. The finite tests are included with their inputs under Periods. They give neither the analytic transfer nor an upper bound on the least period. No interpolation from these small cases is used to justify the statement for eleven or more sites.
