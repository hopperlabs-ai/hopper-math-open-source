> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-20.md#x26).

# Reduced images and Gaussian theta surfaces

For an irreducible source mapping generically d-to-one onto its image, the cycle pushforward counts d copies of the reduced image. Counting each image once therefore requires tracking the generic degrees separately. We examine the arithmetic on the reflected ray with that convention and keep the theta-surface comparison as a separate question.

## Eighteen reduced images suffice on the reflected ray


For a smooth complex genus-three curve $C$ let $X$ be the reflected class of the arithmetic manuscript on $J(C)^2$. As in the counting note, $L_C(k)$ counts the least number of reduced images of integer maps from powers of $C$ whose integral homology classes add up to $kX$. Each occurrence counts once, including repetitions. For every attainable positive $k$ we have

$$
\begin{array}{c|ccc}
k\bmod 3&0&1&2\\ \hline
L_C(k)\ \text{at most}&15&17&18 .
\end{array}
$$

The positive domain is $3,6$ and every integer from 9 on. These bounds apply to both curve types. The exact hyperelliptic example $L_C(10)=16$ in the counting note puts the best universal bound between 16 and 18. The argument concerns this family of images only. It uses a finite certificate and a proof for the entire infinite tail. It makes no optimality claim for the three entries.

## 1. Arithmetic of the images

Let $u_i=(1,0),(1,1),(0,1)$ in that order and $h_i=(1,2),(-1,1),(-2,-1)$. Write $U_i=q(u_i)$ and $H_i=q(h_i)=2\sum_j U_j-3U_i$, where $q$ is the curve class of a column. In these coordinates $X$ has coefficient $-1$ on $U_0^{[a]}U_1^{[b]}U_2^{[c]}$ if $b+2c$ is divisible by three and 2 otherwise, for $a+b+c=3$. Brackets denote divided powers. Use indices modulo three and put
$$
 A_i=U_i^{[2]}H_i,\quad B_i=U_{i+1}U_{i+2}H_i,\quad
 R_i=H_i^{[3]},\quad D=H_0H_1H_2.
$$
Given nonnegative $r_i,d$ and $R=\sum_i r_i\equiv k\pmod3$, set
$$
 a_i=(k+8R)/3-3r_i-8d,\qquad
 b_i=(k-R)/3-3r_i+d. \qquad(\text{1})
$$
Then $\sum_i(a_i A_i+b_i B_i+r_i R_i)+dD=kX$. This follows by substituting the displayed $H_i$. identity.py checks the five parameter coefficients over all ten cubic monomials, with denominators cleared.

We require the coefficients used in a presentation to be nonnegative. A positive square coefficient on $A_i,B_i,D$ costs one image by scaling the last column of $(u_i,u_i,h_i)$, $(u_{i+1},u_{i+2},h_i)$ or $(h_0,h_1,h_2)$ by the square root. On $A_i$ we can also use $2z^2$ for $z\ge2$ at cost one via $(u_i,-z u_i,h_i)$. Here the parallel columns have different absolute lengths, so they are separate even for a hyperelliptic curve. A coefficient $r_i$ on $R_i$ costs $r_i$ copies of the subgroup. These rules follow from the reduced-image degree formula. Zero costs nothing.

## 2. Three contributions suffice for certain $A$ coefficients

**Lemma.** If $a\ge8$ and $a\equiv1\bmod3$, then $a$ is a sum of at most three positive squares or doubled squares, with base at least two whenever doubled.

By Legendre's three-square theorem, Theorem 6.11, it remains to treat $a=4^e a_0$ with $a_0\equiv7\bmod8$. Since $2a_0\equiv6\bmod8$, write $2a_0=X_1^2+Y^2+Z^2$. Reduction modulo eight gives two odd entries $X_1,Y$ and one entry $Z$ equal to twice an odd integer. Thus
$$
 a_0=\left((X_1+Y)/2\right)^2+\left((X_1-Y)/2\right)^2+2(Z/2)^2.
$$
Scale the three bases by $2^e$. Only $e=0$, $|Z|=2$ needs attention. Set $Z=2$. Modulo three, exactly one of the two odd entries is divisible by three. Call it $X_1$ and choose the sign of $Y$ so that $Y+2\equiv0\bmod3$.

For each sign $\epsilon$ reflect $(\epsilon X_1,Y,2)$ in the plane perpendicular to $(1,1,1)$ by subtracting $2(\epsilon X_1+Y+2)/3$ from each entry. This preserves integrality, parity and squared norm. If both last entries have absolute value two, the two distinct sums $\epsilon X_1+Y+2$ are 0 and 6 in some order. This gives $|X_1|=3,Y=1$, hence $a=7$, excluded. One reflection therefore gives an allowed expression. Zero terms may be dropped.

## 3. A construction on intervals

Write $k=3m+r$ with $0\le r\le2$. Use one of these rows. The repeated entry of $(r_0,r_1,r_2)$ is denoted by $p$.

| $r$ | $(r_0,r_1,r_2)$ | $p$ | Additional square sum needed |
|---|---|---|---|
| 0 | $(0,0,0)$ | 0 | none |
| 1 | $(0,0,1)$ | 0 | $t^2-3=x^2+y^2$ |
| 2 | $(0,0,2)$ | 0 | $t^2-6=x^2+y^2$ |
| 2 | $(1,1,0)$ | 1 | $t^2+3=x^2+y^2$ |

Take a positive $t$ prime to three, put $d=t^2+3p-m$ and require $d$ to be a sum of at most three squares. From (1),
$$
 a_i=9m+3r-3r_i-24p-8t^2,\qquad b_i=t^2+3(p-r_i).
$$
We use the closed interval
$$
 \left\lceil(8t^2+24p-3r+3\max_i r_i+8)/9\right\rceil
       \le m\le t^2+3p. \qquad(\text{2})
$$
It ensures $d\ge0$ and $a_i\ge8$, with each $a_i\equiv1\bmod3$. The lemma charges at most nine images for all $A_i$. The three $B_i$ cost at most three when $r=0$ and at most four otherwise, by the table. Together with at most three for $D$ and exactly $r$ for the subgroups, this proves the stated costs wherever the construction applies.

## 4. Every $m\ge 40000^2$

Choose the following polynomials in an integer $s\ge0$.

| Condition | $p$ | $t=t(s)$ | Identity |
|---|---|---|---|
| $r=0,1$ | 0 | $s(s+1)+2$ | $t^2-3=(t-2)^2+(2s+1)^2$ |
| $r=2$ and either $m\equiv1\bmod8$ or $m\equiv0\bmod16$ | 1 | $2s^2-1$ | $t^2+3=(t-1)^2+(2s)^2$ |
| Remaining $r=2$ | 0 | $2s(s+1)+4$ | $t^2-6=(t-1)^2+(2s+1)^2$ |

All three polynomials avoid zero modulo three. Call $s$ good if $t(s)^2+3p-m$ avoids $\{0,7,15,16,23,28,31\}$ modulo 32. These residues contain every possible three-square obstruction. Goodness is periodic modulo 16 because $t(s+16)-t(s)$ is divisible by 16. For each $m\bmod32$ and starting residue of $s$, test the next $h$ indices. At least one is good, with $h=5$ for $r=0,1$ and $h=3$ for $r=2$. The maximum cyclic gaps 1, 3, 5 occur for 19, 11, 2 residues respectively for each of the first two remainders. For $r=2$ those counts are 30, 2, 0. The function `tail` in verify.py checks all residue cases.

Now take the least good $s$ with $t(s)\ge\sqrt m$. It is at least 200 for $r<2$ and at least 141 for $r=2$. By monotonicity and the gap bound $t(s-h)<\sqrt m$. On these ranges $18t(s-h)-17t(s)>0$, as its value and its first and second forward differences are positive at the respective lower endpoints. Hence
$$
 \sqrt m\le t(s)<(18/17)\sqrt m,\qquad 9m-8t(s)^2>9m/289.
$$
Even subtracting 24 leaves more than eight. Thus (2) holds, and goodness ensures $d$ is a sum of at most three squares. This proves the infinite tail.

## 5. Finite certificate

choices.json stores intervals by $r$ and $m\bmod128$, plus individual constructions. Its SHA-256 is `820f8b97e89c70e204b739694b80d77f100927c9d0471cbfca6f14a1e727989a`. Each interval row gives $(p,t,x,y)$. Substitute it in (2), intersect with $3\le m<40000^2$, and take the specified progression. On this progression $d\bmod128$ is fixed. The checker requires $64\nmid d$ and excludes the three-square obstruction after removing factors of four. This needs at most two divisions, so the final residue modulo eight is determined.

Each isolated row gives $(m,d,r_0,r_1,r_2,\text{cost})$. The verifier independently constructs sets of squares and allowed doubled squares, tests one and two contributions, then uses the three-square criterion, a doubled square plus two squares if available on $A$, and Lagrange's four-square theorem, Corollary 6.12 otherwise. These are sufficient costs. Exact minimization is unnecessary.

| Remainder | Interval rows | Isolated rows | Values of $k$ covered |
|---|---:|---:|---:|
| 0 | 16,312 | 10,560 | 1,599,999,999 |
| 1 | 16,312 | 10,558 | 1,599,999,997 |
| 2 | 15,794 | 11,079 | 1,599,999,997 |

The largest isolated $m$ is 527,012. verify.py merges the closed intervals and singletons in each of the 384 progressions, checking every boundary for gaps. The verification receipt covers all 4,799,999,993 attainable positive $k<4,800,000,000$. This is a certificate of interval coverage. It does not enumerate billions of images.

## The one extra witness at $k=453$

Here the basic isolated row costs 16. Use the following 15 images instead. Take one copy of each $R_i$, and give $A_0,A_1,A_2,B_0,B_1,B_2$ the following lists of square coefficients
$$
 (4),\quad(144,36),\quad(144,36),\quad(49,9),\quad(144),\quad(144).
$$
Add two copies of $T(3,1)$ and one of $T(2,3)$, where $T(a,b)$ uses the three columns $((a,b),(a-b,-b),h_0)$. Both triples have three distinct directions. For $x=a(a-b), z=b^2$ the ordered product $q(a,b)q(a-b,-b)H_0$ has coefficients
$$
 (2x^2,4xz,4xz,z^2-xz,-xz/2,-xz/2)
$$
on the displayed six classes. Indeed $q(a,b)=xU_0+abU_1+(b^2-ab)U_2$, and the conjugate column interchanges the last two coefficients. Expand, using $H_i=2\sum U_j-3U_i$. The factor $xz$ is even. The product represents the reduced image whenever the three directions are distinct. This polynomial identity is checked separately in identity.py.

The two coefficient lists are $(72,24,24,-5,-3,-3)$ and $(8,-72,-72,99,9,9)$. The resulting totals are $(156,156,156,147,147,147)$, as required by (1) with $r_i=1,d=0$. The negative coordinates occur only in the expansion. All fifteen images enter positively. exception.py also adds their full exterior vectors for each curve type and checks that deleting the last term fails. The witness lists the columns explicitly.

## Reproduction

The original counting package must be adjacent under its original name for the exterior check. Its source hashes are checked before loading. The other programs use only the standard library. Run these commands from this directory with Python 3.11 and a shell supporting pipefail.
