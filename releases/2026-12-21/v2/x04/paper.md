> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-07.md#x04).

# Six readings and error-correcting panels

The exact six-reading reconstruction has a coding consequence. If two admissible messages agree in any six of eight coordinates they are identical. Distinct codewords thus have Hamming distance at least three, so radius-one balls are disjoint. Seven coordinates give distance at least two by the same argument. The work below lies in constructing the six-coordinate inverses and specifying their common domain. Errors here count altered readings regardless of size.

## Recovering four-bit counts with missing or incorrect readings


**Seven readings can tolerate one missing value. Eight can correct one arbitrarily wrong value or tolerate two missing values.** One explicit eight-scale choice is

$$
                           22,\ 28,\ 34,\ 46,\ 47,\ 53,\ 59,\ 65 .
$$

Any six of them suffice without errors. The argument optimizes the **number of readings** in the integer relaxation. It does not minimize the largest scale. Since every actual four-bit report maps to this model or the infeasible outlier, the sufficiency results apply there too. Whether fewer readings can work on actual reports remains open here.

Decoder · Independent recurrence and checks · Results · Discovery's model · Scale-zero correction

## 1. The model and the exact optimum

We use the integer experiment with the scale-zero correction, independently of the small-scale search for redundant panels. Put $\sigma(t)=(-1)^t$ and $w(0),w(1),w(2)=-1,1,0$ extended with period three. A model sequence is

$$
  8640 C_t=P(t)+\sigma(t)(270E+135Ht)+320(Uw(t)+Vw(2t)).
$$

Here $0\le E\le40$, $U,V\ge0$, $U+V\le16$ are integers. The six free integers are $C_1,C_2,C_3,X,C_5,Y$. Put $C_0=1$, $C_4=1+V+2X$ and $H=E+2Y$. Interpolate $P$ of degree at most five through scales zero to five after subtracting the waves. Include one extra sequence with $C_0=1$ and every positive count zero, representing infeasibility. All scales measured below are distinct and positive.

We need that $P$ has **integer coefficients**. In the Newton expansion at zero, divide the $j$th forward difference by $j!$ for $0\le j\le5$. This divides the contribution from $8640 C_t$. From the sign and its product with $t$ the differences at zero are $(-2)^j$ and $-j(-2)^{j-1}$ for $j\ge1$. Their factors 270 and 135 suffice for all five divisions. Both $w(t)$ and $w(2t)$ are affine modulo three, hence their differences of order at least two vanish modulo three. The remaining factors of $j!$ divide 320. This proves integrality in the falling factorial basis and hence the power basis. All counts at later integer scales are integral by the sixth-difference recurrence in the Discovery argument.

For a chosen panel let distance mean the minimum number of different entries between observations of two distinct model sequences, including the extra one. Write $D_r$ for the largest distance obtainable with $r\ge6$ readings. Then

$$
                     \boxed{D_r=\min(r-5,\lfloor r/2\rfloor).}
$$

To guarantee correction of $b$ arbitrary wrong entries and $s$ known missing positions, the smallest number of readings in this model is therefore

$$
                 \boxed{\max(6+2b+s,\ 2+4b+2s).}
$$

Indeed, distance greater than $2b+s$ ensures uniqueness. If two sequences differ at most there, erase up to $s$ of the differing entries and split the rest into two groups of size at most $b$. A received vector can then be within budget of both. With fewer than six readings even the noiseless design fails in this relaxation.

## 2. Two upper bounds applying to every choice of scales

Fix bounded signals with $E=1$ and $U=V=0$. The six free coordinates have an injective affine map into full sequences. If two sequences were identical, the difference of their smooth polynomials would equal a constant times $\sigma(t)t$ at every positive integer. The even and odd subsequences force the constant to vanish. The initial values then coincide. Any five readings impose at most five rational linear constraints on the six differences, leaving a nonzero integral kernel vector after clearing denominators. Two model sequences can coincide at those five positions. This gives $D_r\le r-5$ and proves the claim below six.

For the second obstruction put $\eta=1$ or $-1$ equal to the sign on the more frequent parity. An allowed difference of sequences is

$$
                      \Delta C_t=t(\sigma(t)-\eta)/2 .
$$

Use $\Delta H=32$, $\Delta P(t)=-4320\eta t$ and leave the bounded signals unchanged. The initial values are integers and $\Delta C_4$ is even. The displayed expression has the stated interpolant, so it holds at every scale. This change vanishes on the more frequent parity, giving $D_r\le\lfloor r/2\rfloor$. Both constructions can use a sufficiently large common $H$ with $E=1$ and the required parity to meet the extra inequalities $H\ge E$ and $E=0\Rightarrow H=0$ as well. There is no assertion that either pair comes from actual reports.

## 3. Explicit panels attaining both bounds

Take $a=\lfloor r/2\rfloor$ even scales congruent to four modulo six and $r-a$ odd scales congruent to five modulo six. All evens must precede all odds in increasing order. One convenient family uses

$$
          142+60j\quad(0\le j<a),\qquad
          491+60j\quad(a\le j<r).
$$

The even moduli $q_t=t/\gcd(t,320)$ exceed 59. The odd moduli $q_t=t/\gcd(t,20)$ exceed 488 and are coprime to three. Suppose two sequences agree in more than $\max(5,\lceil r/2\rceil)$ places. They agree at six or more scales, including at least one of each parity.

## Recover the three bounded signals without a search over all states

Since $P(0)=8640-270E+320(U+V)$ and $P$ is integral, reduction modulo the scale itself eliminates every other smooth coefficient. Put

$$
             B=2U+V,\qquad D=9E+16U.
$$

At an even scale of the prescribed type the residue is

$$
                27(C_t-1)\equiv B\pmod{q_t}.
$$

Here $0\le B\le32$. An infeasible zero reading would require $27+B$ to be zero modulo $q_t$, impossible since it lies from 27 to 59. For a genuine model this congruence determines $B$. At an odd scale of the prescribed type the corresponding identity is

$$
             32B-432(C_t-1)\equiv 3D\pmod{q_t}.
$$

For a given $B$, write $l=\max(0,B-16)$ and $h=\lfloor B/2\rfloor$. Then $l\le U\le h$, $h-l\le8$, and $16l\le D\le360+16h$. This interval has length at most $360+16\cdot8=488$. Thus $D$ is unique and $U\equiv4D\pmod9$ recovers the only possible $U$ in the range. Now $V=B-2U$ and $E=(D-16U)/9$.

These congruences still give uniqueness if there is more than one agreement per parity and the **least common multiple** of each parity's reduced moduli exceeds its threshold. The moduli need not be pairwise coprime.

## Recover the remaining coordinates by interpolation

After matching the bounded signals, the difference $Q(t)$ of smooth polynomials has $Q(0)=0$. At every agreeing point,

$$
              \frac{Q(t)}{t}=-135\,\Delta H\,\sigma(t).
$$

The left side is a polynomial of degree at most four. Choose six agreeing points with both parities represented. They form two consecutive constant-value groups, one for each sign. Rolle's theorem within the groups gives at least four distinct derivative zeros. That derivative has degree at most three, so the polynomial is constant. Both signs occur and therefore $\Delta H=0$ and $Q=0$. This proves the lower bound and the two boxed formulas.

For the eight small scales at the top, every six contain at least two of each parity. The reduced even moduli are $11,7,17,23$, with least pairwise least common multiple 77. The reduced odd moduli are $47,53,59,13$, with minimum 611. These exceed 59 and 488 respectively. Every seven-scale subpanel can therefore lose any one entry.

## 4. Decoder and checks

The decoder tries six supplied entries at a time. For a mixed subset giving the two residue certificates, subtract the known waves and constant and divide by the scale. The fifth divided difference of the remaining polynomial of degree four is zero. The fifth divided difference of the sign vector is nonzero by the same two-group argument. This determines $H$. Interpolate the remaining quartic, verify integrality and parity, then check all provided entries against the resulting model. An all-zero subset proposes the outlier and also has to pass the global check. With $2b+s<D_r$, there are enough unaltered supplied positions to include a suitable six-subset. For the compact panel any six work. The algorithm promises correctness inside that radius. A larger number of wrong inputs can produce a different, closer sequence.

In a saved example, the correct reading at scale 46 was 89,107,675. Changing it to 89,107,676 preserved all other entries. The decoder located the error, restored the count and recovered the bounded signals $E=15,U=6,V=6$ and slope $H=15$. Scales beyond the saved range of 0 through 24 are extrapolations by an independent sixth-difference recurrence. They are not observations from new enumerations.

The replay checks all 6,273 bounded signatures, the 150 saved ordinary/strict pairs, 280 clean six-subsets across ten sequences, 560 single omissions on seven-subsets, 280 double omissions and 240 single substitutions, including changes beyond machine integer precision. It also checks the arithmetic conditions at every length 6 through 256, 24 mixed tests at selected lengths, and eight rejected input variants. A constructed pair agreeing at five compact scales shows how two wrong readings can produce an answer that is accurate to one entry for the other sequence.

The model and the original inverse are credited to Discovery. This separate argument and its Python reader are private and provisional. A returned formal sequence need not be a realizable report. This proof and its error guarantee have not been formalized in Lean. The original six-reading sufficiency theorem has separate formal evidence.

## Reproduction of the compact panel

The second edition repeats the two reconstructions on the compact panel. Its input contains 150 saved pairs. The archive gives counts through scale 24. Later values in this test are generated by sixth differences, so these values test consistency with the recurrence. They are not independent counts at those larger scales.

The check distinguishes 6,273 bounded signatures. For the compact panel it runs 280 six-coordinate trials, 560 one-erasure trials, 280 two-erasure trials and 240 single-error trials. Eight deliberately invalid inputs are rejected. The folder robust-counts-20261221 in the accompanying evidence contains the table, decoder, checker and results. The experiment tests the stated model. Transferring an optimality claim to realized reports would also require realized witnesses for the lower bound.
