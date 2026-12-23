> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x13).

# A probability transition in divisor tests

For the number N of passing tests, the difference between its expectation and the probability of success is the expectation of the positive part of N−1. This quantity measures repeated successes on the same input. We compare collision estimates with boundary and sieve arguments. The group action and sampling measure must be fixed before a second moment can be transferred.

## The point at which counting successes overstates their probability

Working drafts · 21 December 2026

The arithmetic tests of the chapter Rare, printed at the end of this paper, ask whether a number has a divisor of a useful size whose multiples pass near a target. They arise from rotating a union-closed family or imposing more symmetry. For example, in the affine action the number is $p-1$ for a prime $p$. In the projective action either $p-1$ or $p+1$ can work.

One can count every successful multiple, or ask whether there is at least one. These initially agree on average because successes are rare and isolated. The agreement eventually breaks down. A few numbers with many prime factors can supply a large fraction of all hits. This paper proposes a formula for the transition and for the overlap between the two prime tests.

## Three predictions

Draw a uniform integer or a uniform prime in $[N,2N]$. Set
$$
 R=\sqrt{\ln N},\qquad V=\ln R,\qquad U=\ln V,
 \qquad P=R/s,\qquad \rho=2\ln2-1.
$$
A larger $P$ makes the arithmetic test $W\le\ln s$ stricter. For $P$ comparable to a fixed power $V^r$ with $r\ge0$, the following statements use the limit as $N$ grows.

* **An exponent.** The probability has the form $V^{-\mathcal I(r)+o(1)}$. Through $\rho$, put $y=(1+r)/\ln2$ and $\mathcal I(r)=y\ln y-y+1$. After $\rho$ the exponent is simply $r$. Equation (222) also treats the simultaneous test.
* **A factor of two.** At $P=V^\rho$, the chance of at least one success is asymptotically half the expected number of successful multiples, counted once per multiple and shift. On the scale $\ln P=\rho U+\lambda(\ln2)\sqrt{2U}$ the multiplier is the standard normal cumulative distribution at $\lambda$. See equations (226)–(229).
* **An asymmetric overlap.** In a harder test with isolated hits, success may already give a suitably aligned multiple for the easier test. When it does not, a different divisor can be assembled from the available prime factors. The relative contribution of the two mechanisms changes across the transition. The two-term formula (237) gives an absolute error estimate even when the thresholds separate. The interactive graph `joint.html`, in the folder `files` beside this paper, draws its conditional predictions (243) in the limit where the harder parameter tends to infinity.

The constants are for the arithmetic objectives. The original minimum distance in a set family is controlled to a bounded additive error. This preserves the probability exponent in the stated range but can change the constants. These predictions concern asymptotic probabilities and do not specify the sample size at which a given accuracy begins.

## Proof map

The paper has six chapters, called by short names. They are printed below in the order Joint, Collision, Boundary, Sieve, Sums, Rare. Each stands under its own title and has its own section numbers. Equations keep one numbering through all chapters: (193) to (203) are in Rare, (207) to (216) in Sieve, (217) to (225) in Collision, (226) to (233) in Boundary, (234) to (236) in Sums and (237) to (243) in Joint. The argument runs in the following order.

1. Sieve (“A divisor and its complementary factor”) keeps track of the primes of a divisor and of its complementary factor, jointly with up to three tests on nearby multiples. The choices of the tests can depend on the recorded primes. The proof uses the ordinary Siegel–Walfisz estimate in the prime sample.
2. Collision (“Which hits can be counted separately?”) bounds the cost of counting several hits on one number. Below the transition the proof changes the probabilities of the primes to keep atypical counts visible. At the transition one upper bound on the number of recorded primes suffices.
3. Boundary (“The Gaussian window”) counts exact greatest common divisors under the resulting distribution. A successful multiple sees approximately twice as many prime factors in the chosen range as an unconditioned sample.
4. Sums (“Moving a typical sum of logarithms”) uses Fourier estimates to show that a typical subset sum of prime logarithms can be shifted while retaining many nearby sums. The argument gives more precision than the fixed radius required here.
5. Joint (“When success in one action forces success in the other”) transfers prime factors between a successful divisor and the complementary factor. Retaining many choices that omit the same prime allows a direct check that three frequencies cannot cancel. The final step uses a second moment over the candidate transfers.

## Review and scope

The chapters were read by separate AI readers. Their reports are not published. One report checks Sieve, Collision, Boundary and Sums and gives an independent argument for the joint law. A second report checks Joint and the conditioning in the variance calculation, and derives a reverse conditional consequence, which is not used in this paper. A third reader checked all five arguments, with particular attention to the common line, the normal multiplier and the conditioning in (242). Further readers supplied checks and alternative arguments for the weighted phase tests, the Fourier tail, and the shared omitted prime.

The first two reports were written on the first versions of the chapters. Sieve and Sums have not changed since. Collision, Boundary and Joint each have a later version with clarifications. The later Collision clarifies the harmless constant in the scale bound with the band fixed. The later Boundary uses the exact totient identity for compatible opposite shifts. The later Joint clarifies the retained measure in (242), keeps invisible higher powers, and writes the endpoint $v_*\to1$ as a limit. This edition prints the three first versions, the ones those reports read. The clarifications just described are not in the text below, and the later versions are not published.

Two chapters that the others use are printed at the end. Sums, under the title “Moving a typical sum of logarithms”, proves the typical-sum estimate (234) that Joint uses for (240). Rare, under the title “Counting the rare small corrections”, is a chapter of an earlier volume of this project, on symmetry and divisors, which is not published. It defines the tests $W_m(M)$ and $W_1,W_2,W_3$, the count of hits (196) and the aligned condition (203), and it proves (193) and (194). A separate AI reader read Rare and found no material gap in (193) and (194) given (189).

The rest of that earlier volume is not printed here. Three things are used from it. Equation (189) is the consequence of the Siegel–Walfisz theorem that Sieve cites after (208): for fixed $C,B>0$, uniformly for $h\le(\ln N)^C$ and $(a,h)=1$, a uniform prime $p$ of $[N,2N]$ has $\Pr(p\equiv a\bmod h)=1/\varphi(h)+O_{C,B}((\ln N)^{-B})$. Equation (171) is cited once, after (222), and only for the value $\delta=1-(1+\ln\ln2)/\ln2$, which equals $\mathcal I(0)$. The estimates for the minimum distance in a set family, cited in Rare by the names of its chapters Divisors, Fields and PrimePair and by the labels (160) and (183) to (188), are not reproduced. Every statement about actual distances is conditional on them, in particular (195), Rare §7, the remark on distance tests after (222) and the last paragraph of Three predictions. The statements about the arithmetic tests, (222), (226) to (229), (237) and (243), cite nothing else from that volume.

These are working mathematical drafts. The readings described above do not constitute external peer review or a machine-checked proof of the asymptotics. We make no claim here about priority. The graph `joint.html` evaluates the limiting formula (243) and contains no finite family enumeration.

## When success in one action forces success in the other

Working proof draft · 21 December 2026

Use Boundary, including (226), the aligned mean $J$ in (230), and the two-parameter range $P_i\to\infty$, $P_i\le V^{D-10}$ for fixed $D>10$. Write $P_+=\max(P_2,P_3)$ and $P_-=\min(P_2,P_3)$. Use $i$ for the harder index with $P_i=P_+$ and $j$ for the other index. Ties may be broken arbitrarily. Define
$$
     H_i=\frac1{P_+}
        \begin{cases}
             \sqrt\pi&i=2,\\
             2\sqrt{2\pi/3}&i=3 .
        \end{cases}
$$
This counts the harder test on $p-1$ only. In the dyadic prime sample the joint law is
$$
\begin{aligned}
 \Pr(W_2\le\ln s_2,\ W_3\le\ln s_3)
  ={}&J\,\mathcal N(\lambda(P_-))\\
    &+H_i\big(\mathcal N(\lambda(P_+))-
                         \mathcal N(\lambda(P_-))\big)+o(1/P_+).
\end{aligned}                                                     \qquad(\text{237})
$$
Thus the ordinary aligned calculation and the full harder mean occur with different weights. The reason is that between the two thresholds for the number of prime factors, a harder hit is typically isolated among hits of its kind but has many ways to satisfy the looser test.

## 1. Reduction to unfiltered divisors

By the opposite-shift argument of Boundary, §3, pairs using $p+1$ in the projective test have probability $o(1/P_+)$. Work with $M=p-1$. The only missing range after (232) is
$$
         k(P_-)+t<\omega(M)<k(P_+)-t,\qquad t=U^{2/5}.              \qquad(\text{238})
$$
Whenever this interval is nonempty, $\ln(P_+/P_-)>2t\ln2$. We will prove that the **expected number of harder hits** in (238) with no looser success is $o(1/P_+)$. This is an absolute error statement. It does not require a pointwise estimate for every exceptional value of $\omega(M)$.

Take the exact harder divisor $q=(M,u_i)$. For fixed $H$ restrict it to $cRP_+\le q\le H RP_+$ with $c>0$ a fixed lower bound from (223). The tail has mean bounded by (231). On this compact range a harder hit implies
$$
                  q\mid M,\qquad
                  \|i(e-1)R^2/q\|\le C_H/P_+.                     \qquad(\text{239})
$$
There is at most one such multiple for each $q$ when $N$ is large. We may bound the number of bad hits using **all** such $q$, dropping the restriction on the exact gcd. Cover the compact range by a bounded number of dyadic boxes, each of mean $O_H(1/P_+)$ by (211). The bound on repeated band primes after (211) allows us to remove that exceptional set from this count.

## 2. A common omitted prime

Under (239) the allocation law of Sieve, §3 applies. Let $S=E_1\cup E_2$ be the band support, with $E_1$ the primes assigned to $q$ and $E_2$ those assigned to $M/q$. Write $K=|S|=\omega(M)$. In the independent model the probability of $K>3U$ tends to zero by the mean and variance estimates in Boundary. By the typical-sum estimate (234), with model probability tending to one there are at least $2^K/(VU^2)$ companion subsets $A$ with
$$
       \left|\ln\frac{d(A)}{d(E_1)}
                    -\left(\ln\frac{P_-}{P_+}+c_0\right)\right|\le1,   \qquad(\text{240})
$$
where $d(A)=\prod_{\ell\in A}\ell$ and $c_0$ is a sufficiently large fixed constant. Here the deterministic shift has size $O_D(U)$. We may take both these conclusions and disjointness of $E_1,E_2$ under (239) with a total exceptional weight $o_H(1/P_+)$ by (211). They are imposed before restricting to (238).

Put $d_0=d(E_1)$. In (238) we have $d(A)<d_0$ for all large $N$. Hence each companion omits a prime of $E_1$. By pigeonholing, we can retain a family $\mathcal C$ of
$$
                  n_*\ge\frac{2^K}{V U^2 K}
$$
companions all omitting one particular prime $\ell_* \in E_1$. Take a deterministic choice, for example a largest such family with ties resolved by the least prime. Every
$$
                        q_A=q\,d(A)/d_0
$$
is a divisor of $M$. In (240) choose $c_0$ so that
$$
             C_1 R P_-\le q_A\le C_2(H) R P_-
$$
with $C_1$ large enough to satisfy (223) for the looser index $j$ whenever the distance to a multiple is at most $R$. These divisors are below $2j R^2$ for large $N$. It suffices to have
$$
          \left\|\frac{j(e-1)R^2 d_0}{q d(A)}\right\|
                  \le\eta=\frac{1}{C_2(H)P_-}.                     \qquad(\text{241})
$$
The looser target's exact gcd may be larger than $q_A$, which does not invalidate the test.

## 3. The conditional second moment

The three phases in (239) and (241) for any two distinct companions $A,A'$ satisfy the hypothesis of (211). Indeed a zero combination with coefficients $|h_i|\le V^{1000D}$ would give
$$
             i h_0 + j h_1 d_0/d(A)+j h_2 d_0/d(A')=0 .
$$
Clear denominators and reduce modulo $\ell_*$. Since $\ell_*$ divides neither denominator it divides $i h_0$, which forces $h_0=0$. A prime of the symmetric difference $A\triangle A'$ then forces one of $h_1,h_2$ to vanish, hence both. A single companion works by the first step alone. Every nonzero coefficient combination before the common factor $(e-1)R^2$ is between $R^{-o(1)}$ and $R^{o(1)}$ in absolute value. For the lower bound the product of the denominators is at most $Z^{6U}=R^{o(1)}$. For the upper bound use (240). Thus the required amplitudes on $q\asymp RP_+$ are $R^{1+o(1)}$.

On the retained allocations in (238) let $F$ be the fraction of $\mathcal C$ meeting (241), and put $v=2\eta$. With the independent circle phases of (211), and conditional on the seed phase (239), its first two moments are
$$
                    v,\qquad v^2+v(1-v)/n_* .
$$
Only one companion or a pair is required in these identities. To use (211) for $F$ and $F^2$, draw one or two independent uniform ranks in the deterministically ordered $\mathcal C$, allowing repetitions, with the ranks generated by independent uniform variables in $[0,1)$. Fix these variables first. The choices now depend only on the allocation, so (211) applies with at most three phases including the seed. Average the resulting estimate over the uniform variables. This incurs the **same absolute error**, without a factor for the number of companions. Set the test to empty outside the retained allocations. The diagonal uses one companion.

On $F=0$ we have $(F-v)^2/v^2=1$, so the mass of retained seeds with no looser success is
$$
             \ll_H \frac1{P_+}\sup_{\mathrm{retained}}\frac1{n_* v}
                                    +O_H(V^{-100D}/v^2)
                         =o_H(1/P_+).                             \qquad(\text{242})
$$
In fact $2^K>VP_-\,2^t$ by (238), hence $n_*v\gg_H 2^t/U^3$. The second term is negligible since $P_i\le V^{D-10}$. This uses the absolute error version of (211) without conditioning it on a potentially rare marked value. Restoring the discarded seeds and sending $H$ to infinity proves the assertion of §1.

## 4. Putting the ranges together

On (238) the harder hit mean differs from the probability of harder success by $o(1/P_+)$, using (225) for that list paired with itself. Truncation errors were bounded in §5 of Collision. By (242) the same mean therefore gives the probability of simultaneous success there. Subtract the two normal cumulative functions in (229) for the harder single list. The $t$-offsets cost $o(1/P_+)$, also if (238) is empty because then the normalized endpoints are within $2t/\sqrt{2U}$ of each other. Adding (232) proves (237).

## 5. Two conditional predictions

Assume $\mathcal N(\lambda(P_+))$ is bounded away from zero. For $P_+/P_-\to\infty$ put
$$
             v_*=\frac{\mathcal N(\lambda(P_-))}
                         {\mathcal N(\lambda(P_+))}.
$$
By (194), (227) and (237),
$$
 \Pr(\text{looser success}\mid\text{harder success})=
      \begin{cases}
        1-v_*/4+o(1),&\text{affine harder},\\
        1/2-2v_*/9+o(1),&\text{projective harder}.
      \end{cases}                                                 \qquad(\text{243})
$$
Here we use only the evaluation of the aligned integral from Rare, §6 in the new range. At $v_*=1$ these are $3/4$ and $5/18$. At $v_*\to0$ they approach one and one half respectively. In the second case only half of the projective mean comes from $p-1$.

All constants refer to the arithmetic tests. Bounded uncertainty in an extremal distance need not preserve a conditional probability. No statement about finite sample accuracy or external novelty is implicit.

## Which hits can be counted separately?

Working proof draft · 21 December 2026

Use the prime band and dyadic sample. Let $b(x)=\sum_{\ell\in\mathcal P,\,\ell\le x}1/\ell$. All powers of $U$ in upper and lower bounds may depend on fixed parameters. Put $\rho=2\ln2-1$.

## 1. A weighted pair bound

Take $1\le P_i\le V^D$, $1\le W_i\ll P_i$, and centers $A_i=m_i A$ with $A\asymp R^2$ and positive bounded integers $m_i$. For the same $M$, count witnesses
$$
           q_i\mid M,\quad q_i\asymp R P_i,\quad
           u_i\in q_i\mathbb Z,\quad |u_i-A_i|\le W_iR.
$$
All intervals here have fixed comparison constants. Let $C_{12}$ count ordered pairs of these witnesses with $m_2u_1\ne m_1u_2$. Each $q_i$ admits at most a bounded number of $u_i$ in this definition.

Let $1/2\le z\le1$, $0\le\alpha\le1/4$, and $h$ be real. Call $M$ admissible if no band prime divides it twice and
$$
       \omega_{\le x}(M)\le
         2z b(x)+\alpha(\beta-b(x))+h
                               \qquad(1\le x\le Z).                \qquad(\text{217})
$$
Then
$$
 \mathbb E[z^{\omega(M)}\mathbf1_{\mathrm{adm}} C_{12}]
 \ll
 \frac{(1+W_1+W_2)^3\,U^{O(1)}}{P_1P_2}
       2^h V^{2z-2+\max(2z\ln2-1,\,\alpha\ln2)}.                 \qquad(\text{218})
$$
The same bound counts **all** pairs, including aligned ones, if we require $\gcd(q_1,q_2)\le C R(W_1+W_2)$ with a fixed $C$.

To see the key distinction, put $g=(q_1,q_2)$, $q_1=g a_1$, $q_2=g a_2$. Nonalignment forces $g\ll R(W_1+W_2)$ by the nonzero integer difference. Also $(a_1,a_2)=1$. In a block $G\le g<2G$, set $H_i=RP_i/G$, so $a_i\asymp H_i$. Discard empty blocks. Define
$$
       l(y)=\min(V,1+\ln^+ y),\quad
       \sigma=\min(l(G),l(H_1),l(H_2)),\quad
       x=\min(Z,\exp(\sigma-1)).
$$
Here $\ln^+ y=\max(0,\ln y)$. Thus $b(x)=\ln\sigma+O_D(\ln U)$ even at small scales. The cap (217) gives the majorization
$$
     \mathbf1_{\mathrm{adm}}\le
        2^{\,h+\alpha\beta+(2z-\alpha)b(x)}\,2^{-\omega_{\le x}(M)}
$$
on squarefree band valuations. Write $M=g a_1 a_2 k$. On this restriction $z^{\omega(M)}2^{-\omega_{\le x}(M)}$ is the product of the same four weights $f$ on $g,a_1,a_2,k$, taking $u_\ell=z/2$ up to $x$ and $z$ beyond. We can now remove the squarefree restriction in this product upper bound.

Apply (213) with $b=g a_1a_2\ll R^{O(1)}$. This leaves a harmonic sum on three variables and the residual mean $C(Z)$, at a cost $O(U)$ from $T(b)$. By (209), for $J=G,H_1,H_2,Z$,
$$
       C(J)\ll U^{O(1)}l(J)^{z-1}\,\sigma^{-z/2}.
$$
Indeed the part up to $\min(x,J)$ has reciprocal mass $\ln\sigma+O_D(\ln U)$. At least one of $l(G),l(H_1)$ is comparable to $V$ because $G H_1\ge R$. Also $l(Z)=V/U^6+1$. The other two scales have $l(J)\ge\sigma$. Since $z\le1$, the product of the four means is at most
$$
                     U^{O(1)}V^{2z-2}\sigma^{-2}.                 \qquad(\text{219})
$$

## 2. Where the two phase savings come from

The two necessary tests have the form $\|A_i/(g a_i)\|\le w_i$ with $w_i=\min(1,c_0W_i/P_i)$ for a sufficiently large fixed $c_0$. Use the harmonic estimates (214)–(215) as follows. Small bounded scales below one can be replaced by one at a constant cost.

* For $G<\sqrt R$, both $H_i\ge\sqrt R$. Fix $g$, drop coprimality, and sum on $a_1,a_2$ separately. Every nonzero phase in the majorants has amplitude $R^{1+o(1)}$. This gives both savings.
* For $G\ge\sqrt R$, keep coprimality while summing on $g$. A frequency vector $(j_1,j_2)$ has coefficient $A(m_1 j_1/a_1+m_2 j_2/a_2)$. Unless it vanishes, its amplitude is at least a constant times $R^2/(G H_1 H_2)=G/(P_1P_2)$ and at most $R^{1+o(1)}$. A vanishing coefficient requires $a_1\mid m_1j_1$, with $j_2$ then determined. There are $O(1+P_1/(W_1 a_1))=O(1+W_1+W_2)$ possibilities using the bound on $G$. Thus (215) suffices here as well. Coprimality can be dropped in the remaining positive sums.

In each case the phase cost beyond (219) is bounded by $O((1+W_1+W_2)^3/(P_1P_2))$. Restore the cap factor, bounded by $2^h U^{O(1)}V^{\alpha\ln2}\sigma^{(2z-\alpha)\ln2}$. As $G$ runs dyadically each unit interval of $\sigma$ occurs $O(1)$ times. Indeed the minimum is given by the increasing logarithm of $G$ and the decreasing logarithm of $R\min(P_i)/G$, clamped at one. Their crossing is at $V/2+O_D(U)$ in logarithmic scale, below $V$ for large $N$. The lower clamp affects only boundedly many nonempty blocks. Therefore
$$
  \sum_G \sigma^{(2z-\alpha)\ln2-2}
     \ll U V^{\max(0,(2z-\alpha)\ln2-1)} .
$$
This proves (218), including the possible logarithm at equality.

For opposite shifts of a prime, compatibility forces $g\mid 2$. The Chinese remainder theorem and (208) bound each pair probability by $O(U/(q_1q_2))$. Applying the single phase estimate separately after dropping other restrictions gives
$$
              \mathbb E C_{\mathrm{opp}}
                   \ll U W_1W_2/(P_1P_2),                         \qquad(\text{220})
$$
including pairs on the common line. Here we have used that the weights in the conclusion are one, with no restrictions on band primes.

## 3. The aligned contribution in one box

For the second moment of a **single** divisor test take $P_1=P_2=P$, $m_1=m_2$, widths bounded, $q_i$ in the same fixed comparison interval. Let $N_*$ count such divisor witnesses, one per divisor. We can count aligned pairs as well on allowing the bound
$$
 \mathbb E[z^{\omega(M)}\mathbf1_{\mathrm{adm}} N_*^2]
 \ll U^{O(1)} V^{2z-2}
       \left(\frac1P+\frac{2^h V^{\max(2z\ln2-1,\alpha\ln2)}}{P^2}\right).
                                                                  \qquad(\text{221})
$$
Indeed for $g\le R$ this follows from (218). For $g>R$ only $O(1+\ln P)=O_D(U)$ dyadic blocks remain. Keep just the first phase in $g$, using (215), and omit the cap after retaining squarefree band valuations. The two full scales $g,k$ give $U^{O(1)}V^{2z-2}$, the two small scales have bounded harmonic sums, and the phase saves $1/P$. This proves (221).

## 4. The exponent of the probability

Use $W_m(M)$ and $W_1,W_2,W_3$ from Rare. For a **threshold factor** $s$ put $P=R/s$. A single test is $W_m(M)\le\ln s$. Suppose $P\asymp V^r$ for fixed $r\ge0$. Put
$$
 \begin{aligned}
  \rho&=2\ln2-1,\qquad I(y)=y\ln y-y+1,\\
  \mathcal I(r)&=
       \begin{cases}
         I((1+r)/\ln2),&0\le r\le\rho,\\
         r,& r\ge\rho .
       \end{cases}
 \end{aligned}
$$
Then the single-test probability, and also the projective union probability, are
$$
                          V^{-\mathcal I(r)+o(1)}.                 \qquad(\text{222})
$$
For the joint test at the same prime with $P_i\asymp V^{r_i}$, the exponent is $\mathcal I(\max(r_2,r_3))$. These conclusions apply also to the distance tests after the bounded shifts described in Rare, §7, conditional on the uniform distance estimates. At $r=0$ the exponent is the same $\delta$ as in (171). The limit law alone does not entail (222).

Here are the details. Enlarge the fixed $D$ of Sieve to exceed every $r$ used by at least ten. A witness has $q\ge mRP/c_m$ and
$$
 |u-(e-1)mR^2|\le R\sqrt{2m\ln(c_m q/(m RP))},\qquad q\mid M,\quad q\mid u.
                                                                  \qquad(\text{223})
$$
We keep $q\le 2mR^2$. This is exactly the original test, using any successful multiple. For $q>RV^D$ the expected number of pairs $(q,u)$ is $O(UV^{3/2-D})$. Indeed there are $O(R\sqrt V)$ targets, all comparable to $R^2$, and
$$
       \sum_{u\text{ in this interval}}\tau(u)
       \ll\sum_{j\le C R}\left(1+\frac{R\sqrt V}{j}\right)
       \ll R V^{3/2}.
$$
Use (208) and $T(q)\ll U$. For the rest write $2^j m RP/c_m\le q<2^{j+1}mRP/c_m$, $j\ge0$. We may enlarge a final incomplete box. The width parameter is $O(\sqrt{1+j})$ and the phase width is $O(\sqrt{1+j}/(2^jP))$, capped by one. Fixed constants at either endpoint of the allowed range for $P$ can be absorbed in the comparison intervals. By (212) and dyadic summation the total expected count with weight $z^{\omega(M)}$ is at most
$$
                 U^{O(1)} V^{2z-2}/P.                              \qquad(\text{224})
$$
Each $q$ has at most boundedly many admissible multiples, and enlarging $D$ by a fixed constant in the preliminary estimates accommodates fixed endpoint factors.

Conversely choose $q\in[C RP,2C RP]$ with $C$ sufficiently large, and require $\|(e-1)R^2/q\|\le c'/P$ with $c'>0$ sufficiently small. A multiple $w$ within $2Cc'R$ of $(e-1)R^2$ gives (223) using $u=m w$. This box can serve both prime tests at once with $M=p-1$ and $P=\max(P_2,P_3)$. By (212) its weighted count $N_*$ has mean $U^{O(1)}V^{2z-2}/P$ in the sense of matching upper and lower bounds up to powers of $U$. The second moment in (221) applies with center $(e-1)R^2$.

Take $z=\min(1,(1+r)/(2\ln2))$. If $z<1$, split off $\omega(M)\ge 2zU$ using (216) with $y=2z$. The cost is at most $V^{-I(2z)+o(1)}$. On its complement multiply (224) by $z^{-2zU}$. When $z=1$ use (224) directly. The identity
$$
               2z-2-r-2z\ln z=-\mathcal I(r)
$$
proves the upper bound. For the joint test use the component with the larger $P$.

For the lower bound retain the condition (217) with $\alpha=0$, $h=\epsilon U$, and require also $\omega(M)\ge 2z\beta-\epsilon U$. Call these conditions $\mathcal G$, including the band squarefree restriction. The weighted mean of $N_*$ changes by a relative $o(1)$. Indeed in (212) the allocated indicators are independent with expected prefix count $2z b(x)+O(1)$ and total variance $O(U)$. For fixed $\epsilon$ use Chebyshev on a fixed grid in $b(x)$ with spacing at most $\epsilon U/10$ and monotonicity between grid points. The total variation and squarefree errors there are negligible.

Since $2z\ln2-1\le r$, (221) and Cauchy–Schwarz give
$$
 \mathbb E[z^{\omega(M)}\mathbf1_{\mathcal G,N_*>0}]
 \ \ge\
 \frac{\mathbb E[z^{\omega(M)}\mathbf1_{\mathcal G}N_*]^2}
      {\mathbb E[z^{\omega(M)}\mathbf1_{\mathcal G}N_*^2]}
 \ \ge\ V^{2z-2-r-O(\epsilon)+o(1)}.
$$
On $\mathcal G$ the weight is at most $z^{2z\beta-\epsilon U}$. Remove it, then let $\epsilon$ tend to zero. This proves (222) and the joint conclusion.

## 5. Keeping the constants when collisions vanish

Here is a more precise consequence for later use. Let $P_1^*,P_2^*$ denote two threshold parameters $P$ for (223) on the same shift, possibly equal. Assume $1\ll P_i^*\le V^{D-10}$ with each $P_i^*$ tending to infinity, and set
$$
     P_-=\min_i P_i^*,\quad P_+=\max_i P_i^*,\quad
     k(P)=\log_2(VP),\quad t=U^{2/5}.
$$
In the notation of Rare, (196), a hit is counted once per successful multiple, taking $q=\gcd(M,u)$. For (225) truncate both lists at $q\le RV^D$. This costs $o(1/P_+)$ in the probability of any lost hit, by §4. Call the list with parameter $P_+$ the harder list. We have the two error estimates
$$
 \begin{aligned}
  \Pr(\omega(M)\ge k(P_+)+t)&=o(1/P_+),\\
  \mathbb E\left[\mathbf1_{\omega(M)\le k(P_-)-t}\,
     \#\{\text{harder hits with a nonaligned partner}\}\right]
                       &=o(1/P_+).                                \qquad(\text{225})
 \end{aligned}
$$
For a list paired with itself, nonalignment simply means different multiples. The second estimate counts a harder hit at most once even if it has many partners.

The first estimate follows from (216) at $y=2$. For the second, first discard repeated band primes **on the harder hit measure** by the first consequence of (211), over the boxes in §4. The error is $o(1/P_+)$ since the box widths sum to $O(1/P_+)$. For the rest a single cap suffices. Multiply by $2^{k(P_-)-t-\omega(M)}\ge1$. After splitting $M=g a_1a_2 k$ on squarefree band valuations we may sum the four half-weights over all candidates. Repeat §§1–2, now with $u_\ell=1/2$ on the entire band. Each of the four means costs $U^{O(1)}l(J)^{-1/2}$. Two full scales and two others at least $\sigma$ give product at most $U^{O(1)}/(V\sigma)$. Thus summing over dyadic $G$ costs $U^{O(1)}/V$. The dyadic parameters in §4 have $P_i\asymp 2^{j_i}P_i^*$, $W_i\ll\sqrt{1+j_i}$. Summing the phase savings with the cubic width bound of (218), the total is
$$
         \ll\frac{U^{O(1)}2^{k(P_-)-t}}{V P_+ P_-}
                    =o(1/P_+),
$$
as claimed. In (225) one can replace $t$ by any positive quantity growing faster than $\ln U$ and of order $O(U)$ in the upper-tail estimate. For opposite shifts, summing (220) gives $O(U/(P_+P_-))$, negligible at the scale $1/P_+$ if $P_-/U\to\infty$.

The use of a single cap in this last argument is convenient at the transition. The earlier prefix conditions are useful for the exponent when the optimal $z$ is less than one.

## The Gaussian window

Working proof draft · 21 December 2026

Use Sieve and Collision and the arithmetic objectives in Rare. All limits are at a fixed dyadic sampling scale $[N,2N]$ tending to infinity. We keep $D$ fixed and large. Here $V=\ln\sqrt{\ln N}$ and $U=\ln V$.

## 1. Statement

Write $\mathcal N$ for the standard normal cumulative distribution function. For $P=R/s$ set
$$
 \lambda(P)=\frac{\ln P-\rho U}{(\ln2)\sqrt{2U}},
 \qquad \rho=2\ln2-1,\qquad
       k(P)=\log_2(VP)=2U+\lambda(P)\sqrt{2U}.                       \qquad(\text{226})
$$
Suppose $P\to\infty$, $P\le V^{D-10}$. Then
$$
 \begin{aligned}
 \Pr(W_1\le\ln s)&=\frac{(6/\pi^2)\sqrt{2\pi}}P\,
                             \mathcal N(\lambda(P))+o(1/P),\\
 \Pr(W_2\le\ln s)&=\frac{\sqrt\pi}P\,
                             \mathcal N(\lambda(P))+o(1/P),\\
 \Pr(W_3\le\ln s)&=\frac{4\sqrt{2\pi/3}}P\,
                             \mathcal N(\lambda(P))+o(1/P).
 \end{aligned}                                                     \qquad(\text{227})
$$
The last expression is split equally at leading order between $p-1$ and $p+1$. The error is absolute at the scale displayed. For $\lambda\to-\infty$ use (222) to get a rate when $P$ is comparable to a fixed power of $V$.

In particular at $P=V^\rho$ the probability is asymptotically **half** the expected number of successful multiples. For $P=V^r$ with fixed $r>\rho$ the full equivalents (193) hold. Only the arithmetic events and the objectives agreeing to $o(1)$ in the logarithm have these constants. A bounded change in a distance threshold affects $1/P$ by a bounded factor that need not tend to one.

## 2. Exact hits and their marks

We prove a statement about two types of lists. In a single list take $M$ and $m$ as in (223). In the other list take a simultaneous hit for the two actions on $M=p-1$ with $u_2=2w,u_3=3w$, called an aligned hit. Use $s_2,s_3$ in the range above, $P_i=R/s_i$, and put $P=\max(P_2,P_3)$ for this second list. Both lists have a representation
$$
             u=jd,\quad d\mid M,\quad (M/d,j)=1,\qquad
             |jd-A'|\le R f(d/(RP)).                               \qquad(\text{228})
$$
The function vanishes outside its active range, where a test with negative squared width means the empty condition. Inactive points are discarded.

* For one list $u$ is the successful multiple, $A'=m(e-1)R^2$ and
$$
               f(x)^2=2m\ln(c_m x/m),\qquad x\ge m/c_m .
$$
* For the aligned list $u=w$, $A'=(e-1)R^2$. Separate by the value $g=(M/d,6)$ and put
$$
  a_g=\gcd(2,g)/2,\quad b_g=2\gcd(3,g)/3,\quad
  f_g(x)^2=\min\left\{\ln(a_g x P/P_2),\
                         \tfrac23\ln(b_g x P/P_3)\right\}
$$
where both logarithms are nonnegative. This follows from (203) since $d=(M,w)$ and $(M,iw)=d\gcd(g,i)$ for $i=2,3$.

Impose the original target interval from Rare in both cases, so $d\le u=O(R^2)$. It is automatic on any compact $x$-range for all large $N$. Let $K$ count the resulting hits, summed over $g$ in the aligned case. Put $Y=(\omega(M)-2U)/\sqrt{2U}$. Uniformly for real $y$ we claim
$$
     \mathbb E[K\mathbf1_{Y\le y}]=J\,\mathcal N(y)+o(1/P),
                   \qquad \mathbb E K=J+o(1/P).                    \qquad(\text{229})
$$
For a single list $J=\gamma c_m\sqrt{2\pi/m}/P$ where $\gamma=6/\pi^2$ for integers and one for primes. For the aligned list,
$$
 J=\sum_{g\mid6}\frac{\varphi(6/g)}6
      \int_{\mathbb R}\min\left\{\frac{a_g}{P_2}e^{-z^2},\
                                  \frac{b_g}{P_3}e^{-3z^2/2}\right\}\,dz .
                                                                  \qquad(\text{230})
$$
Thus $J\asymp1/P$, uniformly in the ratio of the two factors.

**Compact reduction.** In both cases the active range has $x\gg1$ and $f(x)\ll\sqrt{1+\ln^+x}$ uniformly, using the component with $P_i=P$ for the aligned case. For $x\ge H$ the expected count is
$$
      O\left(\frac{\sqrt{1+\ln H}}{PH}\right)+o(1/P)                 \qquad(\text{231})
$$
for large fixed $H$. Through $d\le RV^D$ apply (211) with one phase $A'/d$ in dyadic boxes of $x$. A dyadic scale $x\asymp h$ costs $O(\sqrt{1+\ln h}/(Ph))$ by dropping the gcd condition. There is at most one $j$ for each $d$ when $P$ is large. For larger $d$ use the short interval divisor count in §4 of Collision. These bounds also allow restrictions on $Y$.

**Truncate the coprimality test.** Fix a compact $x$-interval $[c,H]$ where $c>0$ is small enough for every active range. First impose $(M/d,j)=1$ only for primes $\ell\le h$, for fixed $h\ge3$. This costs $O_H(1/(hP))+o_H(1/P)$ in expected excess hits. In fact a violation requires $\ell\mid j$ and $\ell\mid M/d$. The latter requirement costs at most $1/(\ell-1)$ in the main term of (208) given $d\mid M$. For $h<\ell\le V^{B/2}$ the former requires
$$
                    \|A'/(\ell d)\|\ll_H 1/(\ell P).
$$
Use (211) without additional memberships, since $A'/(\ell R P)=R^{1+o(1)}$ is in the amplitude range. The contribution per prime is $O_H((1/(\ell P)+V^{-100D})/(\ell-1))$ apart from (208) errors, whose sum is negligible. For larger $\ell$ each possible $j$ has only $O(V)$ such divisors, and the total main weight drops by a factor $O(V^{1-B/2})$. There is at most one $j$ for each $d$ in this range. All moduli in these checks are at most $d j=O(R^2)$, so the aggregate errors can again be made negligible.

**Finite local conditions.** With $b_0$ the product of primes through $h$, the retained restrictions, including $g$ if needed, are finite combinations of
$$
 d\equiv a\bmod b_0,\qquad j\equiv r\bmod b_0,\qquad b_1\mid M/d
                  \quad (b_1\mid b_0).
$$
For $j\equiv r$ the phase is $A'/(b_0 d)$ centered at $r/b_0$ with half-width $f(x)/(b_0 P x)$. Use (211) for this phase. Variable widths are justified by partitioning the compact active $x$-interval and sandwiching by constant widths. The functions $f(x)/x$ are uniformly bounded and equicontinuous there, also when $P_2/P_3$ varies. In fact the square root of a clipped logarithm is uniformly Hölder of exponent $1/2$, and the smaller of the two terms has a uniform bound from the harder threshold. Inactive parts can be omitted. First keep the mesh fixed and then let it decrease. Endpoints with zero width have no effect on the result.

In this calculation we may retain $Y\le y$. In (211) the union of the two independent sets has independent indicators with means $2/\ell-1/\ell^2$. The sum has mean and variance $2U+O_D(\ln U)$ by (207), and its standardized law tends to the standard normal law. For example, after centering and scaling by the standard deviation, expansion of the logarithm of the characteristic function at fixed argument $\theta$ gives $-\theta^2/2+O_\theta(U^{-1/2})$ since the sum of the individual third absolute central moments is $O(U)$. Convergence of distribution functions is uniform by continuity of the limit. This proves that the finite local calculation includes a common factor $\mathcal N(y)$, with error $o_{H,h}(1/P)$ after letting the mesh shrink.

**Integrate the local means.** The sum over $r$ averages $j$ uniformly modulo $b_0$, with total width $2f(x)/(P x)$, and the measure in $x$ is $dx/x$. For a prime $\ell$ in the finite conditions the divisibility of $M/d$ by $\ell$ has main conditional probability
$$
  \delta_\ell(d)=
   \begin{cases}
      1/\ell&\text{integers, or }\ell\mid d,\\
      1/(\ell-1)&\text{shifted primes and }\ell\nmid d .
   \end{cases}
$$
In the integer case the coprimality condition contributes $1-\ell^{-2}$. In the prime case write $T_\ell(d)=(1-1/\ell)^{-\mathbf1_{\ell\mid d}}$ for the local harmonic multiplier in (211). Its average over $d\bmod\ell$ is $1+1/(\ell(\ell-1))$, and $T_\ell(d)\delta_\ell(d)=1/(\ell-1)$ identically. Thus the averaged coprimality factor including $T_\ell$ is one. At $\ell=2,3$ for the aligned calculation the corresponding factor is $1/\ell$ if $\ell\mid g$, since we require $\ell\mid M/d$ and $\ell\nmid j$. Otherwise it is $1-1/\ell$ since we require $\ell\nmid M/d$. The other unrestricted factors beyond $h$ in (211) have product tending to one as $h\to\infty$.

Letting $h\to\infty$ and then $H\to\infty$ gives the coefficients $\gamma$ and $\varphi(6/g)/6$ multiplying
$$
                    \frac{2}{P}\int_{\mathrm{active}}f(x)\frac{dx}{x^2}
$$
or its marked version. To evaluate this integral write $2f$ as the length of $[-f,f]$. At height $z$ the lower endpoint for $x$ is $(m/c_m)e^{z^2/(2m)}$ in the single case. In the aligned case it is $\max(P_2 e^{z^2}/(P a_g),P_3 e^{3z^2/2}/(P b_g))$. Integrate $dx/x^2$ first to obtain exactly (229)–(230). All errors are uniform in $y$, and the compact reduction was uniform in the ratio.

## 3. From counts to probabilities

Consider a single list, truncated at $d\le RV^D$. This changes its mean and success probability by $o(1/P)$. By (225), above $k(P)+t$ the probability of any outcome is $o(1/P)$. Below $k(P)-t$ the excess of the mean count over the probability of success is $o(1/P)$, since each hit with a different partner has been charged. In between, (229) bounds the mean number of hits by $o(1/P)$ since $t/\sqrt U\to0$ and the normal cumulative distribution function is uniformly continuous. The contribution retained below the threshold is $J\mathcal N(\lambda(P))+o(1/P)$. This proves the single-list assertion.

For opposite shifts we can remove the $U$ in (220) when counting the full lists. Compatibility implies $(q_1,q_2)\le2$, so
$$
              1/\varphi([q_1,q_2])\le
                            2/(\varphi(q_1)\varphi(q_2)).
$$
Bound the two unfiltered divisor sums separately with (211), including $q/\varphi(q)$ in the one-variable mean as in that formula. Summing the dyadic widths gives $O(1/(P_1P_2))$ for the truncated lists. This is $o(1/\max(P_1,P_2))$ when both parameters diverge. Tails cost $o(1/\max(P_1,P_2))$ in probability by (223) and the estimate following it. In particular the two single-shift answers add for $W_3$, proving (227).

## 4. How far the aligned count goes

Let $P_-=\min(P_2,P_3)$, $P_+=\max(P_2,P_3)$ and use $M=p-1$. Let $F_{23}$ be simultaneous success of the two tests on this shift. By (225) and (229),
$$
    \Pr\big(F_{23},\ \omega(M)\le k(P_-)-t\big)
             = J\,\mathcal N(\lambda(P_-))+o(1/P_+),                \qquad(\text{232})
$$
where $J$ is (230). Indeed success without an aligned pair requires a nonaligned partner of a harder hit. Distinct aligned pairs give distinct harder hits, so the excess count is bounded by (225) applied to the harder list paired with itself. One may cut both individual lists off at $RV^D$ before this argument. An aligned pair lost this way uses at least one discarded hit and each such hit can be in at most one aligned pair. Hence the mean loss is negligible as well.

In the strip $|\omega(M)-k(P_-)|\le t$ or $|\omega(M)-k(P_+)|\le t$ the harder hit mean is $o(1/P_+)$ by (229). Above $k(P_+)+t$ the unconditional probability is negligible by (225). Thus if $\mathcal N(\lambda(P_+))-\mathcal N(\lambda(P_-))=o(1)$, (232) already gives the answer up to $o(1/P_+)$. This includes comparable $P_i$ and the case where both $\lambda$ tend to $+\infty$.

For unequal limiting cumulative probabilities the interval
$$
                 k(P_-)+t<\omega(M)<k(P_+)-t                       \qquad(\text{233})
$$
can carry a positive fraction of the harder hit mean. In that interval one must also count successes produced by other divisors. The chapter Joint addresses this part separately.

## A divisor and its complementary factor

Working proof draft · 21 December 2026

This chapter develops estimates for the arithmetic tests in Rare. The point is to keep the scale fixed. No smoothing in the choice of $N$ is used.

## 1. Notation and basic estimates

Take $n$ uniformly among integers or $p$ uniformly among primes of $[N,2N]$. Use $M=n$ in the first case and one of $M=p-1,p+1$ in the second. Set
$$
 L=\ln N,\qquad R=\sqrt L,\qquad V=\ln R,\qquad U=\ln V.
$$
Fix $D\ge10$. The large constant $B=10^4D$ buys room for taking finitely many sums of errors. Our band of primes is
$$
      \mathcal P=\{\ell: V^B<\ell\le Z\},\quad
      Z=\exp(V/U^6),\qquad
      \beta=\sum_{\ell\in\mathcal P}\frac1\ell=U-O_D(\ln U).
                                                               \qquad(\text{207})
$$
Write $\omega(x)$ for the number of **distinct** primes of this band dividing $x$. Subscripts restrict the count further. Write $\tau(x)$ for the ordinary divisor count and $T(x)=x/\varphi(x)$.

The arithmetic input is the following, uniformly for positive integers $b\le R^{O(1)}$ and arbitrary fixed $A$,
$$
          \Pr(b\mid M)=\frac1{F(b)}+O_A(R^{-A}),
          \qquad
          F(b)=
          \begin{cases} b&\text{integers},\\ \varphi(b)&\text{primes}.\end{cases}    \qquad(\text{208})
$$
This is elementary for integers. For primes it is Siegel–Walfisz, Montgomery and Vaughan, Corollary 11.21, as in (189). It holds for any one reduced residue class in the prime case. All powers in a given application are fixed before the limit is taken.

We use the estimates $\sum_{\ell\le x}\ln(\ell)/\ell=\ln x+O(1)$ and
$$
          \sum_{\ell\le x}\frac1\ell=\ln\ln x+c+O(1/\ln x)       \qquad(\text{209})
$$
over primes. To recall a proof, the logarithmic weight of primes in $(k,2k]$ is at most $\ln\binom{2k}{k}\le2k\ln2$. Dyadic summation gives $O(x)$ through $x$, also on including prime powers with weight $\ln\ell$ since the higher powers contribute $O(\sqrt{x}\ln x)$. Expand $\ln(\lfloor x\rfloor!)$ by prime powers and replace each integer part by its argument at cost $O(x)$. The terms with exponent at least two have sum $O(x)$ as $\sum_{\ell}\ln(\ell)/(\ell(\ell-1))$ converges. Integral comparison for the factorial proves the first estimate. Partial summation, with a convergent error integral, proves (209). See also [the exposition of Mertens' proof by Villarino](https://arxiv.org/abs/math/0504289).

Consequently $T(b)\ll_D U$ uniformly for $b\le R^{O(1)}$. The primes through $V^{B/2}$ cost $O_D(U)$ in the Euler product, while the remaining $O(V)$ factors change it by a multiplier $1+O(V^{1-B/2})$. Moreover
$$
      \Pr(\ell^2\mid M\text{ for some }\ell\in\mathcal P)
                            \ll V^{-B}                              \qquad(\text{210})
$$
by (208). This allows restriction to squarefree valuations in the band where specified. We do not assume that $M$ itself is squarefree.

## 2. Phases at a fixed scale

Put $e(t)=\exp(2\pi i t)$ in sums only. Here are the estimates from [van der Corput's method](https://www.cambridge.org/core/books/van-der-corputs-method-of-exponential-sums/8902E3E7B86C7A91B2F321230E55B44B) that we need, with short proofs for clarity.

For $m\asymp X$ in any subinterval, consider $e(C/m)$. Write $H=|C|/X$. For
$$
 X\ge R^{1/2-o(1)},\qquad R^{1/2-o(1)}\le H\le R^{1+o(1)}
$$
the sum divided by $X$ is $O(R^{-1/13})$. The same relative estimate holds on a progression of step $d\le R^{o(1)}$, with denominator $X/d$, and for sums weighted by $1/m$ with denominator $1/d$.

Indeed, if $\lambda\le |f''|\ll\lambda$ on an interval of length at most $J$, the ordinary exponential sum is $O(J\sqrt\lambda+1/\sqrt\lambda)$ for $0<\lambda\le1$. For small $\lambda$, put $\delta=\sqrt\lambda$. The monotone $f'$ passes within $\delta$ of an integer on $O(1+J\lambda)$ intervals of length $O(\delta/\lambda)$ each. Count their integer points trivially. On each remaining interval, the increments $f(j+1)-f(j)$ for unit steps inside it are monotone and stay in $[k+\delta,k+1-\delta]$ for a single $k$. Summing differences of $e(f(j))$ against $(e(f(j+1)-f(j))-1)^{-1}$ costs $O(1/\delta)$ by summation by parts, since the multiplier has that bound in both supremum and total variation. Boundary points cost $O(1)$ per interval. This proves the estimate, the case of larger $\lambda$ being immediate.

On a progression put $J=X/d$ and $f(x)=C/(a+dx)$. Then $|f'''|\asymp H/J^3=\lambda_3$ with fixed sign. Average $K\asymp\lambda_3^{-1/3}$ translates of the sum after extending its summand by zero. Cauchy–Schwarz and expansion of the square bound the squared normalized sum by
$$
 \ll\frac1K+\frac1K\sum_{h=1}^K\left(
          \sqrt{h\lambda_3}+\frac1{J\sqrt{h\lambda_3}}\right).
$$
Here the second derivative bound applies to the difference with shift $h$, and $1\ll K\ll J$ in the stated range. Taking square roots gives $O(\lambda_3^{1/6}+H^{-1/6})$, which suffices. Partial summation gives the harmonic variant.

We use two consequences for phases modulo one.

* Suppose at most three phases $C_i/m$ have the property that each nontrivial combination $\sum h_i C_i/m$ with $\max |h_i|\le V^{1000D}$ has amplitude in the preceding range. Then any box of intervals on the circle costs its volume times the unconditioned sum, up to normalized error $O(V^{-200D})$. Endpoints can be included or excluded.
* For upper bounds with exact resonances we count the zero frequencies explicitly. A test $\|C/m\|\le w$ with $w^{-1}\le V^{2D}$, where $\|\cdot\|$ means distance to an integer, has a nonnegative majorant of degree $O(1/w)$ with all coefficients $O(w)$ and absolute coefficient sum $O(1)$. We take $0<w\le1$, using the constant majorant for $w$ bounded away from zero.

For both statements use the Fejér kernel $K_h(x)=h^{-1}|\sum_{j=0}^{h-1} e(jx)|^2$. It has integral one, frequencies $|j|<h$ and mass $O(1/(h\delta))$ outside $\|x\|\le\delta$ by the geometric sum formula. For the first assertion convolve each interval expanded by $\delta=V^{-300D}$ with $K_{\lfloor V^{1000D}\rfloor}$ and divide by $1-O(1/(h\delta))$ using an upper bound for the omitted mass. Multiply the majorants. All nonconstant terms together cost $R^{-1/13}V^{O(D)}$. Applying the same upper estimate to a disjoint partition of the complement into boundedly many boxes gives the lower estimate. For the second assertion use $K_h/h$ times a fixed constant with $h$ comparable to $1/w$ and $hw\le1/2$. The sine formula gives a uniform lower bound for $K_h/h$ on the test interval.

## 3. Sampling a marked divisor

The following statement lets us choose further tests **after** looking at the allocation of the primes in the band. For $X$ between $cR$ and $R V^D$ with fixed $c>0$, sum over divisors $q\mid M$ in an interval $I\subset[X,2X]$. Each such pair $(M,q)$ receives the probability of $M$ in the dyadic sample. This is a measure, with no normalization yet. The allocation consists of two sets
$$
              E_1=\{\ell\in\mathcal P:\ell\mid q\},\qquad
              E_2=\{\ell\in\mathcal P:\ell\mid M/q\}.
$$
Fix a squarefree integer $b_0$ made of small primes independent of $N$. We may impose $q\equiv a\bmod b_0$ and $b_1\mid M/q$ with $b_1\mid b_0$. For the unrestricted version use $b_0=b_1=1$. For each possible allocation $E$ we may choose up to three phases $C_i(E)/q$ and intervals for them as in the first consequence of §2. Both the coefficients and the box may depend on $E$, but no other part of the sample. We may ignore any allocations we wish by taking an empty box.

In all these tests we may replace the measure, with total absolute error $O_{b_0,D,c}(V^{-100D})$ summed over allocations, by
$$
             c(a,b_0,b_1)\int_I\frac{dx}x\,
             \mathbb P_0(E)\ \operatorname{vol}(\text{box for }E).      \qquad(\text{211})
$$
The model $\mathbb P_0$ allocates each band prime independently to each of the two sets with probability $1/\ell$, all choices independent. In particular the phases subject to the hypothesis are independent uniform circle variables in this approximation. The constant $c(a,b_0,b_1)$ is the mean on integers $q$ of
$$
             \mathbf1_{q\equiv a\bmod b_0}\,\frac{q}{F(qb_1)}.
$$
For $b_0=1$ it is one on integers and $\prod_\ell(1+1/(\ell(\ell-1)))$ over primes for a shifted prime. In this section the letter $c$ in the interval lower bound is unrelated to this mean.

**Proof.** First require membership of at most $3\lceil U^2\rceil$ specified prime and side pairs without excluding any additional memberships. Let $a_1,a_2$ be the products assigned to the first and second sides. They are individually squarefree, may overlap, and are $R^{o(1)}$. For any one fixed permitted box, (208) reduces the weight on $q$ to
$$
          \mathbf1_{q\equiv a\bmod b_0}\mathbf1_{a_1\mid q}
                     / F(q b_1 a_2).
$$
We can sum the errors over all $q$ and all imposed pairs of products since the number is polynomial in $R$. We will also allow a separate choice of box for each exact allocation with at most $\lceil U^2\rceil$ entries, again only $R^{o(1)}$ choices.

In the prime case replace $T(q b_1 a_2)$ by its local factors at primes through $V^{B/2}$. This costs $O_{b_0}(U V^{1-B/2}/(a_1a_2))$ in the harmonic sum. For integers omit these factors altogether. The local factors at primes of $b_0$ are fixed by the residue class. The remaining product expands into divisibility indicators $h\mid q$ for squarefree $h$ coprime to $b_0a_1$, with coefficient $1/\varphi(h)$ in the prime case. Their total coefficient sum is $O_D(U)$. Terms $h>R^{1/U}$ contribute $O_D(U R^{-1/U}/(a_1a_2))$ since a harmonic sum of multiples of $a_1h$ on $[X,2X]$ is $O(1/(a_1h))$, also when that interval contains only one multiple.

The other progressions have step $b_0a_1h=R^{o(1)}$. Section 2 and integral comparison replace each harmonic sum by its density times the integral and the box volume, with an error $O(V^{-200D}/(a_1h))$. Restoring the mean Euler factors costs $O_{b_0}(V^{-B/2})$ relatively, since the remaining deviations of the means from one are $O(1/\ell^2)$. This also proves the formula for $c(a,b_0,b_1)$. The net result for the imposed memberships is (211) with model probability $1/(a_1a_2)$ and absolute error $O_{b_0,D,c}(V^{-190D}/(a_1a_2))$. In this estimate the coefficients of the phases were fixed throughout the expansion.

To recover exact allocations, set $k=\lceil U^2\rceil$. Having at least $k$ entries costs at most $O((2\beta)^k/k!)$ by counting $k$-subsets of entries with no phases imposed. This beats any fixed negative power of $V$. For a prescribed allocation of size $<k$, use inclusion and exclusion on the other entries through adjacent even and odd orders at most $k+1$. Use the same box, chosen for the prescribed allocation, throughout this particular inversion. In the model the total truncation error summed over these allocations is bounded by $O(e^{2\beta}(2\beta)^{k-1}/(k-1)!)$ for large $U$. The sum of absolute coefficient weights in all prescribed and extra memberships is at most $\prod_{\ell\in\mathcal P}(1+2/\ell)^2\le e^{4\beta}$. The membership errors just obtained are therefore harmless. These upper and lower bounds establish (211), including its absolute error assertion.

There are two useful consequences.

1. On a rectangular test $\|A/q\|\le w\le1/2$ with $A\asymp R^2$, $w\ge V^{-2D}$ and $I=[X,2X]$, the expected divisor count is comparable to $w$. After normalization, the allocation has the independent law up to $O(V^{-90D})$ in total variation. Restricting to the complement of (210) costs at most $O(V^{-80D})$ in this assertion. To see this last point directly, the expected count sharing a repeated band prime in $M$ is bounded using (208) and $\ell^2\mid M$ together with $q\mid M$. In the sum on $q$ the cases $\ell\nmid q,\ \ell\mid q,\ell^2\nmid q,\ \ell^2\mid q$ each cost $O(U/\ell^2)$ after dropping the phase. Sum over $\ell$ and divide by $w$.
2. Under the weight $z^{\omega(M)}$ for fixed $1/2\le z\le1$, the same unnormalized mass is
$$
                 \asymp w\exp(2(z-1)\beta).                         \qquad(\text{212})
$$
On removing (210), $\omega(M)=|E_1|+|E_2|$. In the independent model the corresponding normalization is $\prod_{\ell\in\mathcal P}(1+(z-1)/\ell)^2$, and the changed probabilities in each copy are $z/(\ell+z-1)$. Overlap between the two model copies has probability $O(V^{-B})$ uniformly under these weights. Thus using the sum of the two counts throughout changes all assertions by a negligible amount. Interval versions with a smaller $I$ have the corresponding upper bounds by inclusion.

## 4. Harmonic weights for several divisors

For weights $u_\ell\in[1/4,1]$ on the band define
$$
 f(x)=\prod_{\ell\in\mathcal P,\ \ell\mid x}u_\ell,\qquad
 C(H)=\exp\left(\sum_{\ell\in\mathcal P,\ \ell\le H}
                         \frac{u_\ell-1}{\ell}\right).
$$
For $b\le R^{O(1)}$ we have
$$
          \mathbb E[\mathbf1_{b\mid M} f(M/b)]
                    \ll C(Z)/F(b).                                 \qquad(\text{213})
$$
Indeed expand $\prod(1-(1-u_\ell)\mathbf1_{\ell\mid M/b})$ through an even order near $U^2$. This is a nonnegative majorant by the ordinary alternating inclusion and exclusion inequalities, or by first making independent selections with probabilities $1-u_\ell$. Use (208) for $b$ times a product of at most that many band primes. The main conditional divisibility probabilities multiply. They are $1/\ell$, except for shifted primes when $\ell\nmid b$, in which case they are $1/(\ell-1)$. The remaining error is bounded by the next elementary symmetric sum, at most $(2\beta)^{k}/k!$ for $k\asymp U^2$ near that order. This is negligible relative to $C(Z)\gg e^{-\beta}$. All accumulated (208) errors are negligible too. The product of the means is bounded above by $C(Z)$.

For a free variable $x$ in a dyadic interval $[H,2H]$ with $1\le H\le R^{O(1)}$,
$$
                       \sum_{x\asymp H}\frac{f(x)}x
                              \ll U^{O(1)} C(H).                    \qquad(\text{214})
$$
Fixed enlargements of the interval are allowed. Ignore band primes larger than $H^{1/U^6}$, which enlarges the summand. By (209) the reciprocal mass discarded below $H$ is $O(\ln U)$ even if the retained range is empty. The same positive majorant now uses steps at most $H^{O(1/U^4)}$. Harmonic sums of multiples at step $d$ on $[H,2H]$ are $(\ln2)/d+O(1/H)$. If the retained range is nonempty then $H\ge V^{B U^6}$ and the total rounding error is negligible. If it is empty the claimed upper bound follows by direct comparison.

When $H\ge R^{1/2-o(1)}$, we can insert the one or two phase tests of §2 into (214). Suppose all nonzero resulting frequencies up to the degrees in the majorants have the required amplitude and there are at most $J$ frequency vectors giving zero, including the constant term. The right hand side acquires a factor
$$
                          J\prod_i w_i .                             \qquad(\text{215})
$$
To justify this with alternating coefficients, first majorize $f$ by the nonnegative even truncation. Multiply by the nonnegative trigonometric majorants. The zero-frequency coefficient is $O(J\prod_i w_i)$ and the sum of the truncated arithmetic majorant is bounded as before. For the other frequencies take absolute values **after** estimating each progression sum. The total harmonic coefficient norm from the arithmetic expansion is bounded by $e^\beta$ and the trigonometric norms are bounded. The error is $O(e^\beta R^{-1/13})$, smaller than the asserted bound. These arguments include the case of a test with $w_i\ge1/2$, using a constant majorant.

Finally, in the unmarked sample, for $1\le y\le 2$ and any integer $k=O(U)$,
$$
           \Pr(\omega(M)\ge k)\ll
                      y^{-k}\exp((y-1)\beta).                      \qquad(\text{216})
$$
Use $\sum_{j=0}^{k}\binom{\omega(M)}j(y-1)^j$, which is at least $y^k$ on the event. Formula (208) applies to every term since $Z^k=R^{o(1)}$. The resulting product bound is as in (213), now using $1/(\ell-1)$ for an upper bound. This finite argument avoids applying (208) to an unrestricted exponential moment.

## Moving a typical sum of logarithms

Working proof draft · 21 December 2026

A divisor can be changed by transferring prime factors between it and its complementary factor. On taking logarithms this becomes a question about the number of nearby sums one can make from a given collection of lengths. We need these sums near a translate of a random sum chosen from **that same collection**.

There are related Fourier arguments for random integer sums in [Eberhard, Ford and Green, pp. 10–12](https://arxiv.org/pdf/1508.01870#page=10) and [Burnette, pp. 24–26](https://arxiv.org/pdf/2611.41875#page=24). A related continuous setting is [Peres, Simon and Solomyak on random contractions](https://arxiv.org/abs/math/0502200). Here the allowed lengths are logarithms of primes, the measure is discrete, and we need a bound before passing to any continuous limiting law. We give the details independently. No claim of priority for the Fourier method is intended.

## 1. Statement

Use $B,U,V,\mathcal P$ of Sieve, and put
$$
                  a=BU,\qquad T=V/U^6,\qquad Q=T/a.
$$
The band consists of primes with $a<\ln\ell\le T$. Under $\mathbb P_0$ let $S=E_1\cup E_2$, let $K=|S|$, and write $d(A)=\prod_{\ell\in A}\ell$ for $A\subseteq S$. The measure
$$
                 \mu=2^{-K}\sum_{A\subseteq S}\delta_{\ln d(A)}
$$
is the conditional law of a fair subset sum. Except on an event of probability $O(V^{-B})$ the two allocations are disjoint. Conditional on $S$ and this disjointness, $E_1$ is a uniform subset of $S$.

For a deterministic shift $\Delta=o(T)$, with probability tending to one there are at least
$$
                        \frac{2^K}{V U^2}                            \qquad(\text{234})
$$
subsets $A\subseteq S$ for which
$$
                |\ln(d(A)/d(E_1))-\Delta|\le1.
$$
The same holds with radius $w=w(V)\le1$ and lower bound $2^K m$ provided $T\,m/w\to0$ and $w\ge T^{-\kappa}$ for some fixed $0\le\kappa<2\ln2-1$. Uniformity means the failure probabilities tend to zero uniformly for deterministic shifts in $|\Delta|\le o(T)$. There is no requirement that a seed work for all shifts simultaneously.

## 2. The Fourier estimate

Couple the support to independent Poisson multiplicities of means $2/\ell$. This is possible with failure probability $O(\sum_{\ell\in\mathcal P}\ell^{-2})=O(V^{-B})$ by comparing the probabilities of zero, one and more points at each prime. Prove the high probability assertion for the Poisson model, keeping each copy as a separate length. The coupling transfers the final assertion. In the Poisson model
$$
        |\widehat\mu(\xi)|^2
            =\prod_{s\ \text{sampled}}\frac{1+\cos(\xi s)}2
$$
where $s=\ln\ell$. We use the transform with kernel $\exp(-i\xi x)$.

Choose fixed constants
$$
      \kappa<\kappa'<2\ln2-1,\qquad
      1+\kappa'<\nu<(2-\epsilon)\ln2
$$
with $\epsilon>0$ small. For $q=2^j\le Q$ and also $q=Q$, let $N_q$ count the lengths in $(T/q,T]$. For a fixed large dyadic $J$, use
$$
 \mathcal A_J=\{N_q\ge(2-\epsilon)\ln q
                       \text{ for all these }q\ge J\}.
$$
By (209), $N_q$ has mean $2\ln q+O(1/a)$. The exponential Markov bound for a Poisson lower tail gives $\Pr(\mathcal A_J^c)\ll_\epsilon J^{-c_\epsilon}$ by summing a geometric series, for some $c_\epsilon>0$.

For $q/T\le|\xi|\le2q/T$, $J\le q\le Q$, condition on **just** $N_q$, dropping every other condition and all factors outside this range of lengths for an upper bound. Given $N_q$, its points are independent with weights proportional to $1/\ell$. Partial summation in (209) gives
$$
 \sum_{T/q<\ln\ell\le T}\frac{\cos(\xi\ln\ell)}{\ell}
   =\int_{T/q}^T \cos(\xi s)\frac{ds}s
                     +O(1/a+|\xi|\ln q)=O(1+|\xi|\ln q).
$$
The integral is bounded by integration by parts since $|\xi|T/q\ge1$. Hence
$$
       \mathbb E[\mathbf1_{\mathcal A_J}|\widehat\mu(\xi)|^2]
           \le \left(\tfrac12+O(1/\ln q+|\xi|)\right)^{(2-\epsilon)\ln q}
           \ll q^{-\nu}.                                           \qquad(\text{235})
$$
Here $J$ is sufficiently large and $|\xi|\le2/a$. This conditional estimate is the reason for retaining the typical point counts. Averaging the product without such a restriction can lose the needed power.

For $1/a\le|\xi|\le T^{\kappa'}$, use $N_Q$ alone. We show that
$$
               \sum_{a<\ln\ell\le T}\frac{\cos(\xi\ln\ell)}\ell
                             \ll\ln U
$$
as an **upper** bound. For $s=1+1/T-i\xi$ the absolutely convergent Euler product gives
$$
          \sum_{\ell}\ell^{-1-1/T}\cos(\xi\ln\ell)
                            =\ln|\zeta(s)|+O(1).
$$
The higher powers contribute $O(1)$. Replacing the exponential cutoff by $\ln\ell\le T$ costs $O(1)$ by (209) and the first estimate preceding it. Up to $T$ use $1-e^{-v/T}\le v/T$ for $v=\ln\ell$ and afterwards sum on intervals $[2^jT,2^{j+1}T]$. Removing $\ln\ell\le a$ costs $O(1+\ln a)$. Finally
$$
               |\zeta(s)|\ll\ln(2+|\xi|)+1/|\xi|.
$$
Indeed sum up to $b=\lceil1+|\xi|\rceil$ and replace the tail by $b^{1-s}/(s-1)$, with error at most a constant times $|s|b^{-\Re s}$ by comparison on each unit interval. Thus the logarithmic upper bound is $O(\ln U)$ throughout the range. Since $\ln Q\sim U$, the proof of (235) now gives $O(Q^{-\nu})$ up to $T^{\kappa'}$.

Integrating in dyadic frequency intervals yields
$$
 T\,\mathbb E\left[\mathbf1_{\mathcal A_J}
           \int_{J/T\le|\xi|\le T^{\kappa'}}|\widehat\mu(\xi)|^2\,d\xi\right]
            \ll J^{1-\nu}+T^{1+\kappa'}Q^{-\nu}
            =O(J^{1-\nu})+o(1).                                   \qquad(\text{236})
$$

## 3. Smoothing and counting

Fix a nonnegative smooth probability density $\psi$ supported in $[-1/4,1/4]$. Put $f=\mu*\psi_w$ with $\psi_w(y)=\psi(y/w)/w$. For $|\xi|>T^{\kappa'}$ the integral of $|\widehat\psi(w\xi)|^2$ is $o(1/T)$, uniformly in the stated range, by repeated integration by parts and $\kappa'>\kappa$. Below $J/T$ use $|1-e^{i\xi\Delta}|\le|\xi\Delta|$. The contribution to the squared difference integral multiplied by $T$ is $O(J^3\Delta^2/T^2)$. On the rest use (236) and the bound two on the multiplier. By Plancherel and Markov's inequality, first taking the limit with $J$ fixed and then sending $J$ to infinity,
$$
                T\|f(\cdot-\Delta)-f\|_2^2
                         \longrightarrow0\quad\text{in probability}.
$$
The lengths of the supporting intervals are bounded in probability on scale $T$, since the expected sum of all the sampled lengths is $\sum_{\ell\in\mathcal P}2\ln(\ell)/\ell=O(T)$. By Cauchy–Schwarz, the two densities are within $o(1)$ in total variation in probability.

Call a seed $x$ bad if $\mu([x+\Delta-w,x+\Delta+w])<m$. Whenever $x$ is bad, $f(y)\le\|\psi\|_\infty m/w$ at every $y$ within $w/4$ of $x+\Delta$. Draw $x$ with law $\mu$, translate by $\Delta$ and add independent noise with density $\psi_w$. The resulting density is $f(\cdot-\Delta)$. The probability of drawing a bad seed is therefore at most the total variation distance just estimated plus the mass under $f$ of the region where $f\le\|\psi\|_\infty m/w$. To bound the latter, restrict to supporting intervals of length at most $C T$ and use the bound $C T\|\psi\|_\infty m/w$ there, then let $C$ grow. Since probabilities are bounded by one, the unconditional probability of a bad seed tends to zero as well.

Return to the prime model by coupling and use the conditional fairness of $E_1$. This proves the assertion for general $m,w$. Taking $w=1$, $m=1/(VU^2)$ gives $Tm/w=U^{-8}$ and proves (234).

Only the fixed radius and shifts $O_D(U)$ are needed for the two symmetry tests.

## Counting the rare small corrections

Working proof draft · 21 December 2026

These estimates concern the arithmetic objectives of Divisors, Fields and PrimePair, three chapters of the unpublished earlier volume that are not printed here. They use elementary arithmetic and, for the prime sample, Siegel–Walfisz as in (189). The transfer of **orders of magnitude** to families uses the distance estimates of those chapters. An unknown bounded error in distance does not give an asymptotic equivalent for a rare probability.

## 1. Marginal and joint answers

Write $L=\ln N$ in this chapter. Draw either a uniform integer $n$ or a uniform prime $p$ in $[N,2N]$. Define the following fixed-scale objectives:
$$
 \begin{aligned}
 A_m&=m(e-1)L,\quad Y=mL,\quad c_1=c_2=1,\quad c_3=2,\\
 W_m(M)&=\min_{\substack{q\mid M\\1\le q\le 2Y}}
  \left(\ln\frac{Y}{c_m q}+
       \frac{\operatorname{dist}(A_m,q\mathbb Z)^2}{2Y}\right),\\
 W_1&=W_1(n),\qquad W_2=W_2(p-1),\qquad
 W_3=\min(W_3(p-1),W_3(p+1)).
 \end{aligned}
$$
In a notation such as $W_1(n)$ the argument specifies the divisibility test. The leading term of a distance always uses the actual logarithm of the ground size.

Let $s\to\infty$ with $s\le L^{1/2-\eta}$ for a fixed $\eta>0$. Then
$$
 \begin{aligned}
 \Pr(W_1\le\ln s)&\sim\frac{6}{\pi^2}s\sqrt{\frac{2\pi}{L}},\\
 \Pr(W_2\le\ln s)&\sim s\sqrt{\frac{\pi}{L}},\\
 \Pr(W_3\le\ln s)&\sim4s\sqrt{\frac{2\pi}{3L}}.
 \end{aligned}                                                    \qquad(\text{193})
$$
In the prime sample take $s_2,s_3$ each in this range, both diverging. For $g\mid6$ write
$$
    \pi_g=\frac{\varphi(6/g)}6,\quad
    a_g=\frac{\gcd(2,g)}2,\quad b_g=\frac{2\gcd(3,g)}3 .
$$
The joint asymptotic is
$$
 \Pr(W_2\le\ln s_2,\ W_3\le\ln s_3)
  \sim\frac1{\sqrt L}\sum_{g\mid6}\pi_g
   \int_{\mathbb R}\min\{a_gs_2 e^{-z^2},b_gs_3 e^{-3z^2/2}\}\,dz .
                                                                  \qquad(\text{194})
$$
In particular, if $s_2/s_3\to0$, the joint probability is asymptotically **three quarters** of the affine probability. If $s_3/s_2\to0$, it is asymptotically **five eighteenths** of the projective probability. When both thresholds are much smaller than typical, a single divisor of $p-1$ can help twice. Treating the two rare events as independent gives the wrong order.

For actual distances put $D_1=D(n)$ or $D_{\mathrm{cyc}}(n)$ and use $D_2,D_3$ as in (186). For the corresponding ground sizes $n_i=n,p,p+1$ and fixed $0<x_i<1/2$, write
$$
          E_i=\{D_i\le ei\ln n_i+ex_i\ln L+O(1)\},
$$
where the error denotes any fixed bounded change of threshold. Subject to the distance proofs, (193)–(194) imply
$$
          \Pr(E_i)\asymp L^{x_i-1/2},\qquad
          \Pr(E_2\cap E_3)\asymp L^{\min(x_2,x_3)-1/2}.          \qquad(\text{195})
$$
Indeed the objective changes by $o(1)$ on switching the scale from $L$ to the sampled logarithms, by the argument at (188). A bounded change of threshold rescales each $s_i$ by a bounded factor. For the joint estimate the integral is comparable to $\min(s_2,s_3)$ by restricting to $|z|\le1$ for a lower bound.

## 2. Count the target multiple first

Fix one shift $M$ and one $m$. Put $c=c_m$, $A=A_m$ and
$$
     J(u)=s\frac{cu}{Y}\exp\left(-\frac{(u-A)^2}{2Y}\right).
$$
For an integer $u\in[Y,2Y]$, count a hit if
$$
                    d=\gcd(M,u),\qquad j=u/d\le J(u).           \qquad(\text{196})
$$
Then $W_m(M)\le\ln s$ if and only if at least one hit occurs, for sufficiently large $N$. Indeed any witnessing divisor $q$ is at least $Y/(cs)$, and the nearest multiple $u$ is within $O(\sqrt{L\ln L})$ of $A$, hence in $[Y,2Y]$. Replacing $q$ by $\gcd(M,u)$ can only improve the test with the same multiple. Conversely a hit uses an allowed divisor $d\le u\le2Y$. The choice of a greatest common divisor counts each successful multiple once even if several divisors work.

Write $H=C\sqrt{L\ln L}$ with a sufficiently large fixed $C$. Only $|u-A|\le H$ and $j\le 2cs$ are relevant. We also allow bounded $s>0$ in the estimates through §4, replacing $s$ by $1+s$ in error estimates when necessary.

## 3. Mean weights for exact greatest common divisors

Fix $u=jd$. For an integer sample the probability of $\gcd(n,u)=d$ equals $d^{-1}\varphi(j)/j+O(\tau(j)/N)$, by inclusion and exclusion over the primes of $j$. Here $\tau$ counts divisors. For a prime sample with $M=p-1$ or $p+1$, inclusion and exclusion and (189) give
$$
 \Pr(\gcd(M,jd)=d)=\frac{w_j(d)}d+O_B(L^{-B}),\qquad
 w_j(d)=\frac{d}{\varphi(d)}
   \prod_{\substack{\ell\mid j\\\ell\mid d}}\left(1-\frac1\ell\right)
   \prod_{\substack{\ell\mid j\\\ell\nmid d}}\left(1-\frac1{\ell-1}\right)
                                                                  \qquad(\text{197})
$$
for arbitrary fixed $B$, with products over primes. In fact the test is $d\mid M$ and $(M/d,j)=1$. Conditional on divisibility by $d$, a factor $\ell$ has main probability $1/\ell$ for dividing $M/d$ if $\ell\mid d$, and $1/(\ell-1)$ otherwise. These factors multiply for distinct primes by the formula for $\varphi$. The moduli are at most $u$, and the polynomial number of terms is absorbed by first increasing $B$.

For each $\ell$ write $D_\ell=1+1/(\ell(\ell-1))$ and $E_\ell=1-1/\ell$. Define
$$
          \gamma_j=\prod_{\ell\nmid j}D_\ell
                          \prod_{\ell\mid j}E_\ell .
$$
For every real interval $I\subset[1,CL]$,
$$
            \sum_{d\in I\cap\mathbb Z} w_j(d)
                      =\gamma_j |I|+O_C(\ln L)                 \qquad(\text{198})
$$
uniformly in $j$. For $\ell\nmid j$ the local weight is $1+\mathbf1_{\ell\mid d}/(\ell-1)$. For $\ell\mid j$ it is $1-1/(\ell-1)+\mathbf1_{\ell\mid d}/(\ell-1)$. Expansion gives nonnegative coefficients of $\mathbf1_{b\mid d}$ at squarefree $b$, each at most $1/\varphi(b)$. Replacing the indicator by $1/b$ gives the product defining $\gamma_j$. The sum of coefficient bounds through $CL$ is $O_C(\ln L)$ by
$$
       \prod_{\ell\le CL}(1+1/(\ell-1))=O_C(\ln L)
$$
using the prime reciprocal sum. This bounds the accumulated integer-part errors, and dyadic summation bounds the remaining tail of the mean by $O_C(\ln L/L)$.

Averaging once more gives
$$
               \sum_{j\le T}\gamma_j\sim T.                    \qquad(\text{199})
$$
Indeed after taking out $\prod D_\ell$ the local multiplier at $\ell\mid j$ differs from one by $O(1/\ell)$. Expanding in divisibility indicators gives an absolutely convergent sum after weighting each coefficient at $b$ by $1/b$. Dominated convergence thus gives the product of the means. For every prime it is exactly
$$
             (1-1/\ell)D_\ell+E_\ell/\ell=1.
$$
For the integer case use $w_j(d)=\gamma_j=\varphi(j)/j$ instead. Its mean over $j$ is $\prod_\ell(1-1/\ell^2)=6/\pi^2$ by the same expansion and Euler's evaluation of $\zeta(2)$.

## 4. The first moment

For each $j$ the set $I_j=\{u\in[Y,2Y]:j\le J(u)\}$ is an interval, possibly empty, since $\ln J$ is concave. Sum (197) over $d$ with $jd\in I_j$. Partial summation in (198) gives
$$
   \sum_{d:\,jd\in I_j}\frac{w_j(d)}d
                =\gamma_j\int_{I_j}\frac{du}u+O(j\ln L/L).
$$
All such $d$ are at least $Y/j$. Thus, for the random number of hits $K$, with $\gamma_j$ chosen for the sample at hand,
$$
 \mathbb E K
   =\int_Y^{2Y}\sum_{1\le j\le J(u)}\gamma_j\,\frac{du}u
                  +O((1+s)^2\ln L/L)+O(L^{-3}).                \qquad(\text{200})
$$
When $s\to\infty$, put $u=A+\sqrt Y z$. For fixed $z$ the inner argument tends to infinity and the mean tends to $\gamma=1$ or $6/\pi^2$. On multiplying by $\sqrt Y/s$, the integrand is dominated by a constant times $e^{-z^2/2}$ since the weights are bounded. Hence
$$
                    \mathbb E K\sim \gamma c s\sqrt{2\pi/Y}.
$$
If instead $s>0$ is fixed, the same substitution gives the finite expression
$$
 \lim_{N\to\infty}\sqrt Y\,\mathbb E K
    =\frac{2\sqrt2}{e-1}\sum_{j\ge1}\gamma_j
            \sqrt{\max(0,\ln(c(e-1)s/j))}.                     \qquad(\text{201})
$$
At equality the possible boundary in the limiting integral has measure zero. This formula is for one shift.

## 5. Distinct hits and nonaligned pairs

For hits counted at two targets $u,v$, let the divisibility witnesses be $d,e'$ respectively. They obey $d\gg L/s$, $e'\gg L/s'$ with their respective threshold factors. The probability of joint divisibility in the same integer or prime sample is at most
$$
            L^{o(1)}\frac{\gcd(d,e')ss'}{L^2}+O(L^{-10}) .     \qquad(\text{202})
$$
This follows using the least common multiple, (189) in the prime case, and $h/\varphi(h)=L^{o(1)}$ for $h=O(L^2)$. For opposite shifts the residue conditions either disagree or give one reduced class modulo the least common multiple, and $\gcd(d,e')$ must divide two.

For each $u$ or $v$ there are at most $L^{o(1)}$ divisors. To see this, for each $\epsilon>0$ use $a+1\le 2^a\le\ell^{\epsilon a}$ on powers $\ell^a$ of sufficiently large primes, absorbing the bounded ratios for the finitely many remaining primes in a constant. Thus the opposite-shift sum in (202) is at most $ss' L^{-1+o(1)}$ because both intervals have length $O(H)$.

For a single shift, exclude $u=v$ when the targets are of the same kind, or $3u=2v$ when the pair consists of an affine and a projective target in that order. In either case $\gcd(d,e')\mid\gcd(u,v)$, and $\gcd(u,v)\ll H$ since it divides a nonzero difference of size $O(H)$. Its sum over the remaining integer pairs is at most
$$
             \sum_{b\ll H}b\,(O(H/b)+1)^2=O(H^2\ln H).
$$
Indeed each such $b$ must divide both coordinates for that term to contribute. This gives the same total bound $ss'L^{-1+o(1)}$. All uniform remainder terms are negligible since the number of terms is at most $L^{1+o(1)}$.

For a single shift take $s'=s$. The expectation of excess hits above the first is bounded by the expected number of pairs of distinct hits. This is $o(s/\sqrt L)$ on the indicated range and $o(1/\sqrt L)$ at fixed $s$. The first moment therefore gives (193) and the probability version of (201), adding the two shifts for the projective case. In the joint calculation the error is $o(\min(s_2,s_3)/\sqrt L)$ because $\max(s_2,s_3)\le L^{1/2-\eta}$.

## 6. The same divisor helps both actions

Only the common shift $M=p-1$ with $3u=2v$ remains. Write $u=2w$, $v=3w$, $B=(e-1)L$ and
$$
               d=\gcd(M,w),\qquad j=w/d,\qquad g=\gcd(M/d,6).
$$
Then $\gcd(M,iw)=d\gcd(g,i)$ for $i=2,3$ since $(M/d,j)=1$. Put $z=(w-B)/\sqrt L$. Both hits occur precisely when $w\in[L,2L]$ and
$$
          j\le J_g(w)=\frac wL
                \min\{a_g s_2e^{-z^2},b_g s_3e^{-3z^2/2}\}.       \qquad(\text{203})
$$
Counting distinct such $w$ in expectation differs from the desired probability by $o(\min(s_2,s_3)/\sqrt L)$. Indeed nonaligned pairs have the bound of §5, and two different $w$ give distinct hits in the component with the smaller threshold factor, whose double count is negligible by that same bound.

The joint probability of $\gcd(M,jd)=d$ and $\gcd(M/d,6)=g$ has an expansion as in (197), with the local weights at $\ell=2,3$ modified as follows. These are factors of $w_j(d)$ **including** the local contribution of $d/\varphi(d)$.

* If $\ell\mid g$, require $\ell\nmid j$. For such $j$ the factor equals $1/(\ell-1)$, whether $\ell\mid d$ or not, since $\ell\mid M/d$ is required. For other $j$ it is zero.
* If $\ell\nmid g$, require $\ell\nmid M/d$, independently of $j$. The factor then equals $1$ for $\ell\mid d$ and $1-1/(\ell-1)$ otherwise.

These rules follow by inclusion and exclusion as before, with moduli dividing $6jd$. They preserve (198) since the change concerns just two primes and the indicator coefficients remain bounded. After averaging over $d$ and then $j$ the respective factors are $1/\ell$ and $1-1/\ell$, with every other prime contributing one. In particular the double mean of the modified weights is **exactly** $\pi_g=\varphi(6/g)/6$.

Each set $j\le J_g(w)$ is the intersection of two intervals, so (200) applies with $w$ in place of $u$, the modified weights, and total summation error $O(\min(s_2,s_3)^2\ln L/L)+O(L^{-3})$. After changing variables to $z$, divide by $\min(s_2,s_3)/\sqrt L$. For every fixed $z$ the argument $J_g(w)$ diverges. The error from replacing the average weight by $\pi_g$ tends to zero there and is dominated by a constant times $e^{-z^2}$, since the minimum divided by $\min(s_2,s_3)$ is bounded by the larger of the two fixed Gaussian envelopes including their coefficients. This proves (194) with a relative error tending to zero.

Finally the mean of $\gcd(g,2)$ under the weights $\pi_g$ is $3/2$, that of $\gcd(g,3)$ is $5/3$. At $s_2/s_3\to0$ the first Gaussian gives the limiting minimum after scaling by $s_2$. At $s_3/s_2\to0$ the second does so after scaling by $s_3$. The ratios to (193) are $(3/2)/2=3/4$ and $(2/3)(5/3)/4=5/18$.

## 7. Scope

The true arithmetic expressions $(\Phi-e\ln n)/e$ in (160) and $(P_G-eY)/e$ in (183) have these same small-tail equivalents for diverging $s$ in the indicated range. For the affine and cyclic cases this follows from the $o(1)$ changes in the logarithmic objectives already proved. For projective groups, a bounded subgroup order gives a value at least $\ln L-O(1)$ and cannot be competitive in this range. In the torus case shifting the nearest multiple by up to two units costs $o(1)$ throughout the competitive window, by (185). Thus the event is squeezed between the arithmetic tests with factors $s\exp(\pm o(1))$, which have the same equivalents. The statements involving the actual distances remain (195).
