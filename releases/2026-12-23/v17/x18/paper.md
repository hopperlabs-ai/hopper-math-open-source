> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x18).

# Critical qubit states with minimal support

Balancing the one-site marginals tests criticality. It does not exclude symmetries permuting support points with compensating phases. We study sparse examples by separating the linear balance constraints from the projective stabilizer computation and keeping the endpoint construction visible.

## The smallest support of a critical state with no local projective symmetry


For every $n\ge5$, exactly **$n+2$ nonzero coefficients** suffice and are necessary for a critical $n$-qubit state whose local projective stabilizer consists only of the center. The examples have nonzero Schmidt rank beyond one across every nontrivial bipartition. They realize exactly the phases $\{1,-1\}$ under local determinant-one transformations. This addresses the order-two endpoint alongside Discovery's critical-state result and its independent argument for larger orders.

Here a critical state is a unit vector $\psi$ with each one-site reduced density $I/2$. The groups are products of $SU(2)$ or $SL(2,\mathbb C)$, with no site permutations. A projective stabilizer element sends $\psi$ to a scalar multiple of itself. The center consists of tuples of signs times identity. We count coefficients in one product basis, not terms in a general tensor decomposition. The lower bound even allows independently chosen invertible bases on the sites. If one only wants the phase group and allows extra stabilizers, the support minimum can be smaller.

## 1. The lower bound

First take an orthonormal product basis and let $S\subset\{0,1\}^n$ be the support. Fix $x_0\in S$. The differences $x-x_0$ must generate $\mathbb Z^n$. Otherwise there is a nonzero $\theta\in(\mathbb R/\mathbb Z)^n$ annihilating them modulo one, by a free coordinate or a nontrivial finite cyclic factor of the quotient. The tuple of diagonal matrices with entries $e^{-\pi i\theta_j},e^{\pi i\theta_j}$ then multiplies every supported word by the same phase and is noncentral. Either choice of lift of a coordinate modulo signs suffices.

Consequently $|S|\ge n+1$. If equality holds, the $n$ differences form a unimodular matrix. The probabilities of the supported words express $(1/2,\ldots,1/2)$ in their affine coordinates by criticality. Unimodularity implies that each probability is a multiple of $1/2$. There are at most two positive entries, a contradiction.

**Arbitrary invertible product bases.** For completeness, criticality and a central compact projective stabilizer imply that $\|g\psi\|\to\infty$ whenever the logarithm of the positive polar factor of $g\in SL(2,\mathbb C)^n$ has unbounded norm tending to infinity. Indeed write $g=k\exp(tH)$ with $t\ge0$ and $H$ in the unit sphere of tuples of traceless Hermitian matrices. Its infinitesimal action, also denoted $H$, is the sum on the sites. Criticality gives $\langle\psi,H\psi\rangle=0$. The function $\|\exp(tH)\psi\|^2$ has zero derivative at zero and second derivative $4\|H\exp(tH)\psi\|^2$. This is positive for every such $H$ since $H\psi=0$ would supply a noncentral one-parameter unitary stabilizer. At $t=1$ the minimum of the derivative over this compact sphere is strictly positive. Convexity gives the claimed uniform growth. The same argument shows the complex projective stabilizer is central. If $g\psi=\lambda\psi$, the norm minima applied to $g$ and $g^{-1}$ force $|\lambda|=1$, hence $t=0$.

In an arbitrary product basis the annihilator argument works by conjugating in the complex group. The cube center must be interior to the convex hull of the support in these coordinates. Otherwise a separating linear form through the center gives a nontrivial diagonal one-parameter determinant-one subgroup in this basis whose weights on the support are all nonpositive. Its action on $\psi$ stays bounded for positive time, yet a site matrix has an eigenvalue growing exponentially. This contradicts the polar growth just proved. Therefore in the simplex case the barycentric coordinates of the center are strictly positive and the same unimodular contradiction applies.

## 2. The supporting words

Include $0^n,1^n$ and $n$ other words $T$. Every coordinate occurs as a one in exactly $k$ words in $T$. For $n\ne6$, take all cyclic translates of $k$ consecutive ones, with
$$
 k=\begin{cases}
 2 & n\ \text{odd},\\
 n/2-1 & n\equiv0\pmod4,\\
 n/2-2 & n\equiv2\pmod4,\ n\ge10.
 \end{cases}
$$
Then $2\le k<n/2$ and $\gcd(k,n)=1$. Adjacent translates differ by $e_i-e_{i+k}$ up to sign. These generate the whole coordinate-sum-zero lattice by connectedness. The sums of $1^n$ and any translate are $n$ and $k$, so the words generate all of $\mathbb Z^n$.

For $n=6$, use $k=3$ and the six columns below in the displayed order.
$$
 111100,\quad111010,\quad100110,\quad010001,\quad001001,\quad000111 .
$$
The column matrix has determinant three. Replacing its first column by $1^6$ gives a determinant of absolute value one, also immediate from the row sums. No two supported words are adjacent. The complement of $111100$ is missing. The ordinary cyclic construction with $k=2$ would fail here, since all its differences have even coordinate sum.

In both cases the support has minimum Hamming distance at least two. With $\varepsilon=1/16$, use positive amplitudes with squared moduli
$$
 p_x=\varepsilon/n\ (x\in T),\qquad
 p_{1^n}=\tfrac12-\varepsilon k/n,\qquad
 p_{0^n}=\tfrac12-\varepsilon(1-k/n).
$$
The one-site diagonals equal $1/2$ by the row sums. There is no off-diagonal term since such a term requires adjacent words. Across any nontrivial cut the submatrix on the constant rows and columns has diagonal product $\sqrt{p_{0^n}p_{1^n}}$ and off-diagonal product of magnitude at most $\varepsilon/n$. Its determinant is nonzero. This proves genuine multipartite entanglement.

## 3. Forcing every local axis

For any pair of sites take the real correlation matrix $T_{ab}=\langle\psi,\sigma_a\otimes\sigma_b\psi\rangle$ in the three Pauli directions. Each entry involving $Z$ and a transverse direction vanishes because it flips just one bit. The $ZZ$ entry is at least $1-2\varepsilon$. For unit transverse directions the product observable has norm one and takes the two constant words outside their span. Decompose the state into its projection onto that span and the orthogonal remainder. The absolute expectation is bounded by
$$
 2\sqrt{\varepsilon(1-\varepsilon)}+\varepsilon < 1-2\varepsilon.
$$
Thus the transverse block has operator norm strictly below the $ZZ$ entry. The leading left and right singular lines are uniquely the $Z$ axes. Under any product unitary stabilizing the ray, conjugation rotates the Pauli triples and preserves the correlation matrix. It must preserve these lines. Hence each site either fixes the two basis lines or interchanges them.

Any such permutation of words must preserve probabilities. For $n\ne6$ the zero word has unique probability, so there are no flips. For $n=6$ the zero word can only map to zero or its complement. The latter flip would complement every word, impossible for the displayed set. All factors are diagonal, and the full difference lattice proved above makes each one central. Both scalar signs occur. The complex conclusion follows by §1.

## 4. Small cases and the literature

For a phase group of order two alone, an even number of sites suffices with the equal superposition of the two antipodes. For $n\ge3$ its two-site reduced support is the span of $00,11$, whose only product lines are the two displayed basis lines. Thus every stabilizing tuple is monomial and either flips all bits or none. Multiplying the two amplitude equations gives $\lambda^2=(-1)^{\#\text{flips}}$. Both signs occur, and on odd $n$ simultaneous flips by $iX$ also give a phase of order four. For two sites the same order-two assertion follows by taking a determinant of the two-by-two coefficient matrix.

For three sites every critical pure state is locally equivalent to that two-word state. The two-site reduced density has two equal nonzero eigenvalues by the complementary one-site marginal. Its two-dimensional supporting subspace contains a product vector since the homogeneous quadratic determinant of a pair of two-by-two matrices has a projective zero over $\mathbb C$. Rotate the product vector to $00$. The normalized orthogonal partner in the subspace must have both one-site marginals equal to the projector onto $1$, by subtracting the contribution of $00$ from $I/2$. It is $11$ up to phase. Schmidt decomposition on the first site concludes the proof. Thus the order-two phase group is impossible for three critical qubits. One pure qubit cannot be critical.

Earlier work establishes generic absence of symmetries and gives examples for vector stabilizers. See [Gour, Kraus and Wallach, §III, Lemma 3 and Theorem 4](https://arxiv.org/pdf/1609.01327#page=4). The distinction here is that fixing the vector and preserving its ray give different stabilizers. A noncentral tuple with a nontrivial scalar action may preserve the ray while moving the vector. For background on phases see [Johansson et al., §V](https://arxiv.org/pdf/1202.0716#page=9). This note proposes a support optimum under the critical and projective hypotheses. Historical priority has not been established.

Exact checks · Saved output. The finite checks cover every size from 5 through 26, including the two determinants at six. They supplement the proof for all sizes.

# A separate invariant-degree test on binary supports

The support-minimization problem above and the first degree detected by an invariant have distinct hypotheses. In the next argument the support must carry a unique primitive positive dependence. The resulting test measures the degree at which nonvanishing is possible. A critical state with more than one independent dependence need not satisfy its hypothesis. This companion follows the six-slot argument in the Hopper Math Discovery study and its second valuation calculation.

Take $s$ distinct binary words on $d\ge2$ labelled sites with a positive integer multiplicity vector $w$ of total $m=2q$. Suppose the signed matrix of their columns has one-dimensional kernel generated by $w$, and $w$ is primitive. Then for any nonzero complex amplitudes on exactly these words, the first positive degree of a nonvanishing invariant for the separate determinant-one groups is **$m$ or $2m$**. The proof concerns polynomial invariants on complex tensors. No genericity, absence of adjacency, or choice of phases is needed.

## Why one coefficient suffices

Each site must be balanced in every monomial by the diagonal torus. Thus an integral exponent vector is a multiple of $w$, and the multiple is integral by Bézout applied to its entries. This divisibility argument is due to [Johansson, Ericsson, Sjöqvist and Osterloh, §IV.C, equations (14) to (17)](https://arxiv.org/pdf/1307.6993#page=5), who conclude for irreducible balanced states that the degree of every detecting invariant is a multiple of the total of the primitive weights, which is $m$ here. What is added here is nonvanishing in degree $m$ or $2m$. The support bound $s\le d+1$ follows from rank. In degree $2m$ it suffices to produce a nonzero coefficient of $t^{2w}$ on the support. This is the only allowed monomial, so it cannot cancel at any nonzero amplitudes. For a general balanced list of size $s\le d+1$ the coefficient statement still holds. The inference to arbitrary amplitudes uses the kernel hypothesis.

On a block of two sites in $2h$ slots take the symmetric polarization of the determinant to the power $h$. The nonzero entries on a balanced list have counts $h-b,b,b,h-b$. Its value is
\[
       \frac{(-1)^b}{\binom{2h}h\binom hb}.
\]
This follows by dividing the ordinary binomial coefficient by the number of distinct orderings. Multiplying tests on disjoint site blocks in the same slots is legitimate by multilinear extension. For even $d$ this proves detection at $m$ already.

## Alternate calculation for a missing word

For odd $d$, if a triple misses one of the eight words, write the counts on the four even words and their complements as $r+c_i,c_i$ with $r\ge0$, after complementing if necessary. The common difference follows from balance and the unique relation among the four even signed columns. Permute the four pairs to have $c_4=0$. Write $x_i,y_i$ for the variables, $z_i=x_i y_i$, $P=\prod x_i$, $Q=\prod y_i$, $S=\sum c_i=q-2r$.

The three-site discriminant of the determinant pencil is
\[
 \Delta=4(P+Q)+\sum z_i^2-2\sum_{i<j} z_i z_j .
\]
In $\Delta^q$ the target uses no $y_4$, so exactly $2r$ factors of $4P$ occur and no $Q$ occurs. The remaining coefficient is that of $z_1^{2c_1} z_2^{2c_2} z_3^{2c_3}$ in
\[
             \big((z_1-z_2-z_3)^2-4z_2z_3\big)^S.
\]
Call the contribution with $k$ copies of $-4z_2z_3$ by $T_k$. It is
\[
 T_k=(-4)^k\binom Sk
       \frac{(2S-2k)!}{(2c_1)!(2c_2-k)!(2c_3-k)!}
\]
whenever all factorials are defined. Indeed the sum of the two negative-variable exponents in the other factor is even. For the falling factorial $(x)_k$,
\[
 v_2(T_k/T_0)=k-v_2(k!)+v_2((2c_2)_k)+v_2((2c_3)_k).
\]
Here $v_2((2S)_{2k})=k+v_2((S)_k)$ by separating the even factors. The displayed difference is positive for $k>0$, proving nonvanishing. For $S=0$ the constant is one. Pair the remaining sites using $h=2q$. This proof does not assume nonvanishing of any coefficient on a full eight-word triple.

## When all triples contain all words

On $4q$ slots use two equal ordered halves and leave one site $\alpha$ out of the site pairings $M,M'$ in the two halves. At $\alpha$ average the alternating pairings across the halves. With $p$ ones in the first half the resulting value is $(-1)^p/\binom{2q}p$, since the nonzero matchings are exactly the complementary ones. An individual split of the doubled multiplicities has the form $w+z,w-z$ where $\mathbf1\cdot z=X_i\cdot z=0$ for every $i\ne\alpha$ and $X_i$ is the bit row. The paired determinant formula shows that its sign relative to $z=0$ is
\[
 (-1)^{z\cdot(X_\alpha+\sum_{ij\in M} X_i X_j+\sum_{ij\in M'} X_i X_j)} .
\]
The ordering weights are positive. It suffices that the parenthesized vector be in the binary span of the constant row and the other bit rows. The central split contributes strictly.

If the augmented rows are dependent modulo two, omit a participating bit and use identical pairings. Otherwise $s=d+1$ and the rows form a basis. Replacing $ab,cd$ in one half by $ac,bd$ adds $(X_a+X_d)(X_b+X_c)$ in the binary field. Any such product with a nonzero outside coefficient in the basis suffices by taking that outside index as $\alpha$.

To see why one exists, suppose every product $(a+b)(c+d')$ is affine on the four displayed bits. At a value of $a+b$ killing the coefficient of $d'$ on moving terms to one side, every setting of $a,c$ occurs by triple coverage. This forces equal coefficients on $c,d'$ and on $a,b$. Hence the relation is a product of two shifted parities equal to zero. The constant after completing the product cannot be one because both parities vary. Fix $a,b$. Every edge among the other sites has constant parity on one class of $a+b$. It cannot do so on both by basis independence. Color by that class. Two edges of one color force the third edge of their triangle to have that color by adding parities. Every triangle, and thus the complete graph, is monochromatic. On the common class every bit is now a fixed translate of $a$ or of one further bit $c$. All four combinations of $a,c$ occur by coverage. The four columns add to zero modulo two, contradicting independence. This proves the needed switch. The assumption of full coverage already forces at least eight columns here.

## Direct example attaining the factor two

Use $00000$ twice and use $01110,10111,11011,11101$ once each. All five sites balance. In signs the submatrix of the first four sites on the last four columns is the all-ones matrix minus twice the identity, of determinant $-16$. The kernel therefore has the required dimension. Bit five repeats bit one identically on this support.

Five qubits have exactly one invariant of degree six up to scale, and it is an odd function under permutations of the sites. Both facts are in [Đoković and Osterloh, p. 11](https://arxiv.org/pdf/0804.1661#page=11), who take the invariant from Luque and Thibon (J. Phys. A 39, 371). We include a proof. For one site let $U$ be the invariant slot space in six copies of the standard representation. Its permutation character is the number of fixed three-subsets minus the number of fixed two-subsets, since the weight-zero and weight-two spaces of every nontrivial even highest-weight summand cancel. Thus $\dim U=5$ and a transposition has trace one, with exactly two negative eigenvalues. The top alternating tensor on $U$ is fixed by slot permutations and alternating in the five sites. It spans the symmetric degree-six invariant space, since the sum of the fifth powers of the character over the 720 permutations is 720. The example is unchanged by exchanging sites one and five, so this invariant vanishes. The doubled coefficient above is nonzero. Hence the first degree is exactly twelve.

The exact controls count all 720 permutations, test all 32 affine relations on a quartet, check the minor and balance, and compare 1,771 coefficients to their predicted valuations through $S=20$. The unbounded statement is proved by the written argument. This is internal review without formal verification or a claim of priority.

The finite controls were repeated for the second edition. They include 720 permutations, 32 affine tests and 1,771 valuation comparisons. The general conclusion depends on the argument above.
