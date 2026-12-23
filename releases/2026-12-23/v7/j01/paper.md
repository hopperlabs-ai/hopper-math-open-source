> HopperLabs Mathematics · Working paper, second edition. Written with AI systems and read in full by AI readers (Claude). Human readers are welcome. See [what changed](../notes-01.md#j01).

# Cycles as tables and the wall skeleton

Encode a move by its consumed and produced multiplicities. Forgetting the multiplicities leaves a support test. Consider two rules consuming respectively one and two copies of the same object. Both pass a support test from a singleton, but only the first fires. A geometric application needs a multiplicity-preserving realization of each scheduled move. We retain the two arguments as Part I and Part II, each with its own numbering. This comparison is the proposed common statement. Any stronger identification in either part remains subject to review.

# Part I

## Cycles as tables: the tame monoid, depth in the Hodge cone, and a route to the open Weil sixfolds

Part I is aimed at the Hodge conjecture, through the Weil classes on abelian varieties. Every statement carries one tag: proved, computed, conjecture or idea. All classes, degrees and intersection numbers are computed in exact integer arithmetic in the exterior algebra H_*(A, Z). The searches for a least multiple or a least degree (Tables 1 and 2 and the end of Section 5) use an integer programming solver that works in floating point, and each cycle it returned was then checked in exact arithmetic. That no smaller multiple or degree exists rests on the solver and was not certified exactly, except where a proof or the lattice computation of Section 5 gives the same value (2 and 4 for Q(i), n = 3). The gauge at a Jacobian point (Section 3) is a linear programme solved in floating point. The programs are not published. Part II does the converse: it takes the catalyst ideal of a pair of tables and develops it.

## 0. The abstraction in seven lines

1. **The Gram class.** A subvariety Z of an abelian variety has a Gram class, a positive semidefinite Hermitian form equivalent to its cohomology class. On a Weil-type abelian 2n-fold the Hodge classes of the very general member span a three-dimensional space, the Hodge plane B = Q·L^n ⊕ W, and inside it the classes of effective cycles lie in a round cone x ≥ 2ⁿ|c|.
2. **The tame monoid.** On the square of a Jacobian, A = Jac(C)⊗O_K, the cycles built from the curve (images of products of symmetric powers of C under the maps x ↦ x⊗α) form a monoid whose Gram classes multiply: the class of a tame cycle is a product of n rank-one binary forms. It is a toric monoid. A tame cycle is a table whose rows are tuples of K-rational angles.
3. **Theorem L.** For every n and every imaginary quadratic K, a tame effective cycle lies exactly on the boundary of the round cone. For K = Q(√−3) it is reduced and cyclically symmetric, and primitive for n ≤ 5 (computed); for n = 2 it is Schoen's surface.
4. **Depth.** The distance of a class from the wall of the round cone is an integer-valued quadratic form q on the Hodge lattice. Split families have lattice points at depth 0; non-split families have none, and the first layer is an arithmetic invariant.
5. **Integer bounds for the open sixfold family** (Q(i), discriminant −3; open means that no reviewed proof exists, see the note in Section 8): every effective threefold with a Weil part has degree at least 1080, and writing the basis Weil class as a difference of effective threefolds costs at least 2160, against 831.4 over the reals.
6. **A hole and a test.** For Q(i), n = 3, the primitive boundary class of degree 480 is not tame though twice it is: a hole on the wall at the ramified prime. And a limit of cycles from the very general member cannot be glued through thin intersections: it is connected in codimension one.
7. **The route.** One Weil surface lent to an open sixfold makes a split eightfold. Split eightfolds contain the squares of genus-4 Jacobians, where Theorem L gives the cycle. What remains is one deformation statement, the case n = 4 of what Schoen proved for n = 2.

## 1. Setting

(A, L) is a polarized abelian variety of dimension 2n with an action of an imaginary quadratic field K whose two eigenspaces V₊, V₋ on the tangent space have dimension n (Weil type). Coordinates z on V₊, w on V₋, unitary for L. Ω = dz₁…dz_n ∧ conj(dw₁…dw_n); the Weil classes are W = {cΩ + c̄Ω̄}, a two-dimensional rational space. The Hodge plane is B = Q·L^n ⊕ W; on a very general member it is all of the Hodge classes of degree 2n. The K-Hermitian form H of the polarization has signature (n, n); the family is *split* when (−1)ⁿ·det H is a norm from K.

The results used below are quoted from an earlier note of this project on the Gram class of a cycle and the cycle gauge. That note is not published, and its proofs are not repeated here. We call it the Gram-class note and keep its labels. For s = x·L^n/n! + cΩ + c̄Ω̄:

- (Theorem B) s is strongly positive ⇔ x ≥ 2ⁿ|c| ⇔ (deg s)² ≥ (C(2n,n)/2)·L^{2n}·|η_s·η_s| and deg s ≥ 0, η_s the Weil part. Classes of effective cycles are strongly positive.
- (Theorem G) An effective cycle with class on the boundary x = 2ⁿ|c| is annihilated by the holomorphic n-form Φ_u = dz₁…dz_n − u·dw₁…dw_n, and conversely.
- (Theorem E′) A nonzero rational class on the boundary exists only in split families.
- M_B(η) = sqrt(C(2n,n)·L^{2n}·|η·η|/2) is a lower bound for the total degree of any representation of a Weil class η as a difference of effective cycles with classes in B.

Theorem B, with the Haar average over graphs of unitary maps that proves it, is Lemma 1 of G23 (§1). The inequality of Theorem B for classes of effective cycles and the vanishing of Φ_u on every component of a boundary cycle are derived in G23 (§1) and again in G38 (Part I, §1). Theorem E′ and the bound M_B are quoted from the Gram-class note. Three more things are taken from that note. The correlation of an n-dimensional subvariety Z is r(Z) = |∫_Z dz₁…dz_n ∧ conj(dw₁…dw_n)| / (‖dz₁…dz_n‖·‖dw₁…dw_n‖), with L² norms on Z. The number M(η) = 2ⁿ·sqrt(L^{2n}·|η·η|/(2·C(2n,n))) is a lower bound for the total degree of every representation of η as a difference of effective cycles, on every Weil 2n-fold and with no condition on the classes of the two cycles (Theorem D of that note). The gauge N(α) of a rational class is the infimum of deg Z⁺ + deg Z⁻ over all representations α = [Z⁺] − [Z⁻] by effective cycles with rational coefficients; N_Z is the same with integral cycles, and a subscript names the variety. The surface Z₂ is the union of two copies of C×C in Jac(C)², C of genus 2, with K = Q(i); it has degree 24 and self-intersection 32 (computed there), and it is described in Section 6.

## 2. The tame monoid

K = Q(√−D), O_K = Z[τ] with τ² = tτ − N. C a smooth curve of genus n, Y = Jac(C) with theta class θ, and

    A = Y ⊗ O_K        (= Y × Y, with O_K acting through its action on O_K ≅ Z²),        L = θ ⊗ Norm.

A is of K-Weil type and lies in the split family (its Hermitian form is a sum of hyperbolic planes). These points fill a locus of dimension 3n − 3 in a family of dimension n².

**Definition 1 (tame cycles).** For α ∈ O_K∖0 let ι_α : Y → A, x ↦ x⊗α. For pairwise non-proportional α₁,…,α_r and k₁ + … + k_r = n the *tame generator*

    g = W_{k₁}⊗α₁ + … + W_{k_r}⊗α_r

is the image of ∏ C^{(k_j)} under (D_j) ↦ Σ ι_{α_j}(D_j). (W_k is the image of the k-th symmetric power in Y, W_n = Y.) A *tame cycle* is a non-negative integral combination of tame generators, with any choice of translates and of signs ±α_j. The *tame monoid* 𝒯_n(K) is the monoid of their classes in H_{2n}(A, Z).

**Lemma 2 (torus formula).** proved. Let ε₊, ε₋ ∈ O_K⊗C be the dual basis to the two embeddings (v = α·ε₊ + ᾱ·ε₋), and in the Pontryagin ring H_\*(A, C) = Λ^\*(H_1(Y)⊗C²) put

    u₊ = Σ_i (a_i⊗ε₊)∧(b_i⊗ε₊),    u₋ = its conjugate,    2u₀ = Σ_i [(a_i⊗ε₊)∧(b_i⊗ε₋) + (a_i⊗ε₋)∧(b_i⊗ε₊)]

for a symplectic basis a_i, b_i of H_1(Y, Z). Then

    [C⊗α] = α²·u₊ + 2N(α)·u₀ + ᾱ²·u₋,
    [W_{k₁}⊗α₁ + … + W_{k_r}⊗α_r] = ∏_j [C⊗α_j]^{k_j} / k_j!,

the Weil classes are span(u₊ⁿ, u₋ⁿ), and u₀ⁿ is a multiple of the Poincaré dual of L^n. So B = span(u₀ⁿ, u₊ⁿ, u₋ⁿ), and a combination of tame generators has class in the Hodge plane exactly when every mixed monomial u₊^a u₀^b u₋^c cancels.

Proof. [C] = Σ a_i∧b_i in H_2(Y), and ι_α is linear, which gives the first formula. The class of the image of a product under addition is the Pontryagin product of the classes, and the map ∏ C^{k_j} → ∏ C^{(k_j)} has degree ∏ k_j!. K acts on H_1(Y)⊗ε₊ by one embedding; its top exterior power is the line of u₊ⁿ, which is one of the two eigenlines defining W. The Sp-invariant part of H_2(A) is spanned by u₊, u₀, u₋ and the dual of L^{2n−1} is invariant of K-weight zero, so it is a multiple of u₀; the dual of L^n is then a multiple of the n-th Pontryagin power (the standard identity relating Pontryagin powers of the dual curve class to powers of the polarization; checked exactly for n ≤ 5 in both fields). ∎

**Lemma 3 (annihilation).** proved. Φ_u vanishes on the tame generator g exactly when ∏ α_j^{k_j} / conj(∏ α_j^{k_j}) = u. In terms of the angles θ_j of the α_j: Σ k_jθ_j ≡ θ₀ modulo π.

Proof. At a general point the tangent space of g is spanned by vectors t_i⊗α_{j(i)} with t₁,…,t_n a basis of T_Y (tangent lines of the canonical curve at n general points span). Φ_u on them is det(t)·(∏α − u·conj ∏α). ∎

**Proposition 4 (degree is a sum of norms).** proved. Let Z = Σ m_g·g be a tame effective cycle with class in B and all g annihilated by one Φ_u. Then

    deg Z = ((2n)!/κⁿ) · Σ_g m_g ∏_j N(α_j)^{k_j} / k_j!,        κ = gcd(2, t)   (2 for Q(i), 1 for Q(√−3)).

Proof. The Weil part of [Z] is S·(e^{2iθ₀}u₊ⁿ + conj) with S the sum on the right (the leading coefficient of the torus formula). u₊ⁿ·u₋ⁿ = n!²·(−1/D′)ⁿ with D′ = 4N − t², and L^{2n} = (2n)!·(D′/κ²)ⁿ. On the boundary deg = 2ⁿ|c|·L^{2n}/n!, and the normalization η·η = (−1)ⁿ·2·4ⁿ|c|²·L^{2n}/(2n)! (G23, §1) converts S into |c|. ∎

So the degree of a boundary cycle is a height in the plain sense: a sum of products of local norms. A boundary class of given degree has finitely many tame effective representatives, all with generators of bounded norm, and they can be listed.

## 3. The boundary is reached in every dimension

**Theorem L.** proved; the last clause (gauge = M_B) uses the bound M_B of the Gram-class note (not published). Let K be any imaginary quadratic field, n ≥ 1, C any smooth curve of genus n and θ₀ the angle of any element of K^×. There is a tame effective cycle Z on Jac(C)⊗O_K with

    [Z] ∈ Q·L^n ⊕ W,        Φ_u|_Z = 0  (u = e^{2iθ₀}),        Z·Z = (1 + (−1)ⁿ·2/C(2n,n)) · (deg Z)² / L^{2n}.

Hence on Jac(C)⊗O_K the pseudoeffective classes in the Hodge plane fill the whole round cone {x ≥ 2ⁿ|c|}, its interior and every rational boundary ray consist of effective classes, every rational boundary ray is spanned by a tame effective cycle, and the gauge of a Weil class taken inside the Hodge plane equals M_B(η).

Proof. Write α_j = |α_j|e^{iθ_j}. By Lemma 2, for a combination Σ m_T [T] of tuples T = (α₁,…,α_n) the coefficient of a mixed monomial is a sum of the numbers

    Σ_T m_T·N(∏α_T)·e^{2i ε·θ_T},        ε ∈ {1, 0, −1}ⁿ not constant.

On the torus 𝕋 = {θ : Σθ_j = θ₀} these exponentials are non-trivial characters, so their Haar integrals vanish. Let E be the real space of functions on 𝕋 they span and μ : 𝕋 → E^* the evaluation map. The Haar mean of μ is 0. If 0 were not interior to the convex hull of μ(𝕋), some nonzero f ∈ E would be ≥ 0 on 𝕋 with integral 0, hence f = 0. The angles of elements of K^× form a dense subgroup of R/πZ, so the K-rational points of 𝕋 are dense and 0 is interior to the convex hull of their images. The values of the characters at K-rational points lie in K, so 0 is a positive rational combination: this gives weights m_T > 0 with all mixed monomials cancelling. Every T has angle sum θ₀, so Φ_u vanishes on Z (Lemma 3). The Gram class of a class in B is x·1 + 2ⁿ(c|e₊⟩⟨e₋| + h.c.); a kernel vector forces x = 2ⁿ|c|, and the displayed equality is that condition in intersection numbers. The rays obtained have phases β/β̄, β ∈ K^×, which are dense in the circle; the cone they span contains the interior of the round cone, and its closure is the round cone. ∎

Theorem L is the Haar identity on U(n) that proves Theorem B (Section 1) restricted to the maximal torus and then to a finite set of K-rational points: a cycle with class in the Hodge plane is a *design* on the torus for the characters ε·θ. When K has extra units the design is a coset of a group:

**Theorem L′ (explicit cycles).** proved for all n; the numbers below computed.
(a) K = Q(√−3), ζ = e^{iπ/3}, ω = ζ². For k₀ ∈ Z/3,

    Z_n(k₀) = Σ over a + b + c = n with b + 2c ≡ k₀ (mod 3) of   [ W_a⊗1 + W_b⊗ζ + W_c⊗ω ]

lies on the boundary, every component with multiplicity one.
(b) K = Q(i), α_k = 1, 1+i, i, −1+i for k ∈ Z/4. For k₀ ∈ Z/4,

    Z_n(k₀) = Σ over a₀ + a₁ + a₂ + a₃ = n with a₁ + 2a₂ + 3a₃ ≡ k₀ (mod 4) of   2^{a₀+a₂} · [ W_{a₀}⊗1 + W_{a₁}⊗(1+i) + W_{a₂}⊗i + W_{a₃}⊗(−1+i) ]

lies on the boundary (a common power of 2 can be divided out).

Proof. The ordered tuples with indices summing to k₀ form a coset of the subgroup {Σk_j = 0} of (Z/m)ⁿ, m = 3 or 4; a character ε is trivial on it only if ε is constant modulo m, and for ε ∈ {1,0,−1}ⁿ that means constant because m ≥ 3. The weights make m_T·N(∏α_T) constant. Collecting ordered tuples into multisets multiplies each generator by n!. ∎

Examples. n = 2, Q(√−3): Y⊗ζ + (C⊗1 + C⊗ω) = Δ + C×C, Schoen's surface. n = 2, Q(i), k₀ odd: the surface Z₂ of Section 1. n = 3, Q(√−3):

    k₀ = 0:   Y⊗1 + Y⊗ζ + Y⊗ω + (C⊗1 + C⊗ζ + C⊗ω)            three abelian threefolds and one image of C×C×C,
    k₀ = 1:   (W₂⊗1 + C⊗ζ) + (W₂⊗ω + C⊗1) + (W₂⊗ζ + C⊗ω)        three copies of C⁽²⁾×C.

n = 4, Q(√−3), k₀ = 0: Y⊗1 + (W₃⊗ω + C⊗1) + (W₃⊗ζ + C⊗1) + (W₂⊗ζ + W₂⊗ω) + (W₂⊗1 + C⊗ζ + C⊗ω).

**Table 1.** computed. P is the primitive integral class on a boundary ray of the unit cycles above. The programs are not published.

| K | n | L^{2n} | deg P | P·P | ratio P·P/(deg²/L^{2n}) | least tame effective multiple of P |
|---|---|---|---|---|---|---|
| Q(i) | 2 | 24 | 24 | 32 | 4/3 | 1 on odd rays (Z₂), 2 on even rays |
| Q(i) | 3 | 720 | 480 | 288 | 9/10 | 2 on even rays (degree 960), 4 on odd rays |
| Q(i) | 4 | 40320 | 13440 | 4608 | 36/35 | at most 4 (odd), at most 6 (even) |
| Q(i) | 5 | 3628800 | 483840 |  | 125/126 |  |
| Q(√−3) | 2 | 216 | 36 | 8 | 4/3 | 1 (Schoen) |
| Q(√−3) | 3 | 19440 | 1080 | 54 | 9/10 | 1 |
| Q(√−3) | 4 | 3265920 | 45360 | 648 | 36/35 | 1 |
| Q(√−3) | 5 | 881798400 | 2449440 |  | 125/126 | 1 |

deg P = 2^{2n−1}(2n−1)!! for Q(i) (proved, section 4) and 2·6^{n−1}(2n−1)!! for Q(√−3) (computed, n ≤ 5); in each case deg P = M_B of the Weil part of P; for Q(i) this is the primitive Weil class. The searches for least multiples are complete for n ≤ 3 by Proposition 4.

**Table 2.** computed: Theorem L in fields with no extra units, least-degree tame boundary cycle on the real ray among generators of norm ≤ 30. Each has class in the Hodge plane and the boundary ratio exactly. The program is not published.

| K | n = 2: degree, Z·Z | n = 3: degree, Z·Z |
|---|---|---|
| Q(√−2) | 96, 128 | 15360, 36864 |
| Q(√−7) | 1176, 1568 | 164640, 98784 |
| Q(√−11) | 1452, 968 | 159720, 23958 |
| Q(√−5) (class number 2) | 1200, 3200 | 120000, 144000 |

**Two gauges at a Jacobian point.** computed. The program is not published. The unrestricted gauge of a Weil class at Jac(C)⊗O_K is smaller than M_B: it drops towards the bound M of Section 1, because the abelian subvarieties Y⊗α are graphs of scalar unitary maps and the Weil class is a Fourier coefficient of that family. Linear programme over tame generators: 16.000 for Q(i), n = 2 (M = 16, M_B = 24), where M is reached; 199.0 for n = 3 with norms ≤ 13 (M = 192, M_B = 480). For Q(√−3) the same programme gives 42.25 for n = 2 with norms ≤ 26 (M = 41.57) and 834.4 for n = 3 with norms ≤ 13 (M = 748.2). Whether the value reaches M as the norm bound grows was not determined. Those representations use classes outside the Hodge plane and cannot leave the Jacobian locus. The gauge that matters for the family is the one inside the plane, and Theorem L says it has no gap.

**Markman's sixfolds.** computed. For Q(i), n = 3 the primitive boundary class is P = 4·(L³/6) ± Re Ω. This is the class E = (2/3)L³ + η₁, of degree 480 and self-intersection 288, that the Gram-class note proposed as the extremal class of this family. At Jacobian points

    2E = (W₂⊗(−1+i) + C⊗i) + (C⊗(−1+i) + C⊗1 + C⊗(1+i)) + 4·(W₂⊗i + C⊗1) + (C⊗i + W₂⊗(1+i)) + 4·(Y⊗1),      degree 960.

## 4. Depth in the round cone

**Definition 5 (depth form).** For a Weil family let B_Z = B ∩ H^{2n}(A, Z) (a lattice of rank 3, the same on every member) and for s ∈ B_Z with d = s·L^n

    q(s) = d² − (C(2n,n)/2)·L^{2n}·|η_s·η_s| = (1 + ε·C(2n,n)/2)·d² − ε·(C(2n,n)/2)·L^{2n}·(s·s),        ε = (−1)ⁿ.

**Lemma 6.** proved, given Theorems E′ and F of the Gram-class note (not published): the anisotropy uses E′, the formula for r(Z) uses F. q is an integer-valued quadratic form of signature (1, 2) on B_Z. s is strongly positive ⇔ q(s) ≥ 0 and d ≥ 0. For an effective cycle Z with class in B, r(Z)² = 1 − q(Z)/deg(Z)², where r is the correlation of Section 1. If the family is non-split, q is anisotropic over Q.

Proof. d, s·s, L^{2n} are integers and C(2n,n) is even; the second expression follows from s·s = d²/L^{2n} + η·η and η·η = ε|η·η|. The rest is Theorems B and E′ of Section 1 and Theorem F of the Gram-class note (on the correlation r) rewritten. ∎

**Theorem P (the first layer).** proved, given Lemma 6. In a non-split Weil family every effective n-cycle Z with class in the Hodge plane, in particular every effective n-cycle on a very general member, satisfies q(Z) ≥ m(H) ≥ 1, where m(H) is the least positive value of q on B_Z. Consequently

    r(Z) ≤ sqrt(1 − m(H)/deg(Z)²),
    deg Z⁺ + deg Z⁻ ≥ sqrt(M_B(kη)² + 4·m(H))     whenever kη = [Z⁺] − [Z⁻] with classes in B_Z.

Proof. q(Z) ≥ 0 by positivity, q(Z) ≠ 0 by anisotropy, and q is integral. For the second line the two parts have equal degree d and Weil parts differing by kη, so one of them has M_B at least M_B(kη)/2, and d² ≥ (M_B(kη)/2)² + m(H). ∎

In a non-split family the wall of the cone carries no lattice point and the correlation deficit of a cycle of degree d is at least m(H)/(2d²): the wall can be approached only by cycles of growing degree. In a split family depth 0 is occupied (Theorem L).

**Theorem P′ (the lattice for Q(i)).** proved for the lattice; values computed (the program is not published). Take the family through Eⁿ × Eⁿ, E = C/Z[i], K acting by i on the first n factors and by −i on the last n, polarization of type (d₁,…,d_{2n}). Then B_Z = Z·(L^n/n!) ⊕ Z·Re Ω ⊕ Z·Im Ω (the three classes have content 1 and pairwise disjoint supports in the monomial basis), (Re Ω)² = (Im Ω)² = (−1)ⁿ·2^{2n−1}, and for s = (a; b, c):

| Family | q(a; b, c) | split | lowest layers: reduced value, class, degree |
|---|---|---|---|
| fourfolds, (1,1,1,1) | 144·(a² − 4(b²+c²)) | yes | 0: (2;1,0), 24 |
| fourfolds, (1,1,1,3) | 432·(3a² − 4(b²+c²)) | no | 3: (5;3,3), 180.  4: (2;1,1), 72.  8: (2;1,0), 72 |
| sixfolds, (1⁶) (Markman) | 14400·(a² − 16(b²+c²)) | yes | 0: (4;1,0), 480.  1: (9;2,1), 1080 |
| sixfolds, (1⁵,3) (open) | 43200·(3a² − 16(b²+c²)) | no | 3: (7;3,0), 2520.  11: (3;1,0), 1080.  12: (10;3,3), 3600 |
| eightfolds, (1⁸) | 2822400·(a² − 64(b²+c²)) | yes | 0: (8;1,0), 13440 |

For the principal polarization and every n, q = ((2n)!/n!)²·(a² − 4^{n−1}(b² + c²)), so the primitive boundary classes are 2\^{n−1}·L\^n/n! ± Re Ω and ± Im Ω, of degree 2^{2n−1}(2n−1)!!.

**Corollary 7 (integer bounds in the open sixfold family).** proved. On a very general member of the family of Q(i)-Weil sixfolds of type (1,1,1,1,1,3) (discriminant −3, where the Hodge conjecture has no reviewed proof; see the note on the word open in Section 8):

1. Every effective threefold whose class is not a multiple of L³/6 has class (a; b, c) with a ≥ 3 and degree at least 1080.
2. If η₁ = Re Ω is written as [Z⁺] − [Z⁻] with Z^± effective, then deg Z⁺ + deg Z⁻ ≥ 2160. The bound over the reals is 831.4.
3. For kη₁ the total degree is at least 720·⌈2k/√3⌉ for even k and 720·⌈2(k+1)/√3⌉ for odd k (both parts have the same a, and their Weil parts differ by k). Values: k = 2: 2160; k = 4: 3600; k = 6: 5040; k = 12: 10080. Per unit: 1080, 900, 840, 840, with limit 831.4.
4. 3a² − 16(b² + c²) is never 1 or 2 (3a² is 0, 3, 11 or 12 modulo 16), so m(H) = 3·43200 and r(Z)² ≤ 1 − 129600/deg(Z)².
5. The classes nearest the wall are (7; ±3, 0) and (7; 0, ±3), degree 2520, r² = 48/49; then (25; 9, 6)-type classes of degree 9000 with r² = 624/625.

On Markman's family the same computation gives N_Z(η₁) ≥ 960 for the very general member.

## 5. A hole on the wall

**Theorem H₂ (the class of degree 480 is not tame).** proved, with one finite verification computed (the programs are not published). Let K = Q(i), n = 3, E the primitive class on an even boundary ray. Then E lies in the lattice generated by tame classes and 2E is tame effective, but E is not a non-negative integral combination of tame generators, with generators of any norm.

Proof. Suppose E = Σ m_g [g], m_g ≥ 0. The Gram form of E vanishes on Φ_u and each term is non-negative, so every g with m_g > 0 is annihilated: ∏ α_j^{k_j} is real. Reduce modulo 2. A primitive α ∈ Z[i] has type A (α ≡ 1), B (α ≡ i) or C (α ≡ 1 + i modulo 2; then α = (1+i)γ with γ odd). The class of W_k⊗α modulo 2 depends only on the type, and a generator is congruent to a multinomial coefficient times a type monomial A\^{[a]}B\^{[b]}C\^{[c]} (divided powers). Let c be the number of C factors. If c is odd, an odd Gaussian integer would be a rational multiple of 1 ± i: impossible. If c = 0, the product is ≡ i^b and real, so b is even: the generator is ≡ 0, A^{[3]} or A·B^{[2]}. If c = 2 and the generator is not ≡ 0, it is W₂⊗((1+i)γ) + C⊗α with 2i·γ²α real; γ² ≡ 1, so α ≡ i and the generator is ≡ B·C^{[2]}. The ten type monomials are linearly independent modulo 2 and E ≡ A·C^{[2]} + B·C^{[2]} (computed). The monomial A·C^{[2]} cannot be produced. ∎

Computed around it: on the odd rays the least tame multiple is 4 (complete search, generators of norm ≤ 34). For n = 2 the even rays have least multiple 2 (complete search). In the language of the wall skeleton of Part II the boundary ray is a wall, its lattice is generated by the annihilated generators (rank 6 of 10 for n = 3), and the wall class of the primitive class is torsion of order 2, 4, 1 for Q(i) even rays, Q(i) odd rays, Q(√−3). For Q(√−3), where 2 is inert, there is no hole for n ≤ 5, and for n = 3 the tame representative of the primitive class is unique: by Proposition 4 the norm budget is 3/2, which only unit vectors fit, and the linear system has one solution. computed

Filling the hole from outside the wall: E + X is tame effective for a tame effective X of degree 162 (least found with norms ≤ 5). computed

## 6. A test for deformations

**Theorem Q (no merging through thin intersections).** proved. Let 𝒜 → Δ be a family of abelian varieties over a disc and Z_t (t ≠ 0) effective n-cycles on A_t forming an algebraic family with limit cycle Z₀ on A₀. Call two components of Z₀ *adjacent* if they meet in dimension n − 1, and let the *clusters* be the classes of the generated equivalence relation. Then, after a finite base change, Z_t = Σ_c Z_t^{c} with Z_t^{c} effective algebraic cycles such that Z_t^{c} tends to the part of Z₀ supported on the cluster c. In particular the class of each cluster of Z₀ is a Hodge class on A_t for all t.

Proof. It is enough to treat an irreducible component 𝒵 of the total space. Let ν : 𝒵̃ → 𝒵 be its normalization; the limit cycle is ν_* of the divisor of t on 𝒵̃. The complete local rings of 𝒵̃ are normal domains of dimension n + 1, so by Grothendieck's connectedness theorem the germ of the central fibre 𝒵̃₀ at any point stays connected when a closed subset of dimension ≤ n − 2 is removed. Hence two components of 𝒵̃₀ through a common point are joined by a chain of components through that point meeting in dimension n − 1. ν is finite, so their images are components of Z₀ in one cluster: each connected component of 𝒵̃₀ maps into one cluster. Let 𝒵̃ → Δ′ → Δ be the Stein factorization. The connected components of 𝒵̃₀ are the fibres over the points of Δ′ above 0, and the fibres over the points of Δ′ near one of them are connected, closed, and converge to it. Pushing these forward by ν and grouping them by cluster gives the cycles Z_t^{c}. They are closed analytic in A_t, hence algebraic. ∎

**Corollary 8.** proved. Let P be the primitive integral class on a boundary ray of a split family. If an effective cycle of class jP on a special member A₀ is a limit of effective cycles on very general members, then each of its clusters has class a positive multiple of P; so it has at most j clusters, and for j = 1 it is connected in codimension one.

Proof. A cluster class is the limit of an effective class on a very general member, so it lies in the round cone of B. The ray is extremal, so every summand lies on it, and its integral points are the multiples of P. ∎

What the test selects. proved case by case.

- Schoen's Δ + C×C: the components share the diagonal curve. One cluster.
- Z₂ = A ∪ B for Q(i) (two copies of C×C, A·B = 12): for general translates A and B meet in points, there are two clusters, and neither [A] nor [B] is in B. That configuration is not a limit. With the Abel map based at a Weierstrass point, A = {(x + y, −y)} and B = {(y′, x′ + y′)} share the curve C × 0 (take y = 0, y′ = x, x′ the hyperelliptic conjugate of x): one cluster. Conjecture 3 of the Gram-class note, that Z₂ deforms with the abelian variety over the principally polarized Q(i)-Weil family, is to be read for that translate.
- Z₃(0) for Q(√−3): with the signs T = {(x − y, z − y) : x, y, z ∈ C} the image of C³ meets Y × 0, 0 × Y and the diagonal along the surfaces (C − C) × 0, 0 × (C − C) and the diagonal copy of C − C. One cluster: a flower, three abelian threefolds attached to one central threefold along three copies of C − C. At a general point of each of these surfaces the two threefolds span a four-dimensional space, so the union is locally a normal crossing divisor in a smooth fourfold. With general signs or translates the components meet in curves and the test fails.
- Z₃(1) for Q(√−3): take the first component as {(D − p, −p)} and the second as {(q, D′)} with D, D′ in translates of W₂ = C + C. The theta divisor W₂ is symmetric up to translation, so −C lies in a translate of W₂, and with that translate the two components share the surface {(q, −p)}. The other pairs are the same up to the cyclic symmetry.

From n = 3 on the sign matters at a deeper level: C⊗α and C⊗(−α) have the same class and differ by a Ceresa cycle, so the 2^{n−1} sign variants of a generator are homologous and, for a general curve, not expected to be algebraically equivalent. This is the third level of the slack profile (the class group; in the toric models of tables the clique class, here the Griffiths group) appearing inside the tame monoid. idea

Consequence for Markman's family. idea, resting on Theorem H₂ and Corollary 8. If E (degree 480) is effective on the very general principally polarized Q(i)-Weil sixfold, its limit at a Jacobian point is a threefold in Jac(C)² that is connected in codimension one and is not a sum of products of symmetric powers of C. Otherwise the least effective multiple there is at least 2.

## 7. What it unifies

A *moment monoid*: a set of atoms, a report map to a lattice, the free monoid of multisets of atoms. Its *slack profile* has three levels, and its cone has a depth.

| | Tables (the catalyst note of Part II, Section 1) | Tame cycles (Part I) | All cycles on a Weil 2n-fold (the Gram-class note) |
|---|---|---|---|
| atoms | rows in {0,1}^V | tuples of K-rational angles | subvarieties |
| report | margins on faces | Gram class = product of n binary forms | Gram class |
| cone | marginal cone, polyhedral | round cone in the Hodge plane | pseudoeffective ⊆ strongly positive |
| depth | least cell count; holes and forced moves live at depth ≤ 2Δr (Theorems A and C of the catalyst note) | q; split ⇔ depth 0 occupied | q; Theorem P |
| level 0: is the report hit | holes: E₆, E₇, 72 holes of K(3,3) | E of degree 480 for Q(i), n = 3 (Theorem H₂) | the Hodge conjecture; the integral one |
| level 1: joined after a loan | catalyst ideal; cost 1 at K(4,6) | configuration of signs and translates; Theorem Q | Friedlander's W; André's motivated classes; the Weil surface of section 8 |
| level 2: what no loan removes | clique class L/L₂ | Ceresa classes of sign variants | Griffiths group |
| certificate | rank, parity (K₄ pattern) | type monomials modulo the ramified prime | norms: 3 is not a norm from Q(i) |

Earlier results in this language:

- "One unit of slack" for three-way tables, the single lent row of K(4,6), the one Schoen surface that makes Markman's Cayley class effective (an identity computed in the Gram-class note): loans of size one, at levels 1, 1 and 0.
- Our papers on holes (M017 and M018 on types E₆ and E₇, M021 on the Ehrhart strip conjecture, M027 on four-way tables): level 0 at small depth. Theorem H₂ is the same phenomenon on a wall of a round cone, and like the K(3,3) holes it closes on doubling.
- The norm and non-norm line found by an earlier study of this project for sixfolds (not published): anisotropy of the depth form (Lemma 6), with the integer consequences of Corollary 7.
- The Haar identity of Theorem B, Schoen's surface, the surface Z₂: the cases "U(n)", "n = 2, Q(√−3)", "n = 2, Q(i)" of Theorem L.
- The shape "local gains ≤ height ≤ size": Proposition 4, the degree of a boundary cycle is a sum of norms.

## 8. The route to the Hodge conjecture for the open sixfolds

**Step 1: a loan of one surface changes the discriminant.** proved (the first statement is Schoen's argument, used by Markman from sixfolds down to fourfolds). Let A be a K-Weil 2n-fold with form H and B a K-Weil surface whose form H_B has det H_B = (−1)^{n+1}·det H modulo norms. Then A × B is a split Weil (2n+2)-fold, W_{A×B} = W_A ⊗\_K W_B, and every Weil class of A is pr_{A\*}(ξ·pr_B^\*w) with ξ a Weil class of A × B and w ∈ W_B a divisor class. So the Hodge conjecture for split Weil (2n+2)-folds over K implies it for all Weil 2n-folds over K.

The loan costs a bounded factor in the gauge: if w = D⁺ − D⁻ with D^± effective and t^±·L_B − D^± nef, then

    N_A( pr_{A*}(ξ·pr_B^*w) ) ≤ (2(t⁺ + t⁻)/(n + 1)) · N_{A×B}(ξ).

Proof of the inequality. For an effective (n+1)-cycle Z on A × B and an effective divisor D on B, Z·pr_B^\*D is effective (move D by a translation). Its degree is at most t·Z·pr_B^\*L_B·Lⁿ, and pr_B^\*L_B·Lⁿ ≤ (2/(n+1))·L^{n+1} on effective cycles, comparing the two expansions in L_A, L_B term by term (L_B³ = 0). Pushing forward to A does not increase the degree, since L − pr_A^\*L_A is nef. ∎

For the open family: H = diag(1,1,1,−1,−1,−3), B the Weil surface with form ⟨1, −3⟩, and A × B is a split Q(i)-Weil eightfold.

**Step 2: split eightfolds.** The Weil classes on split Weil eightfolds are not known to be algebraic (Markman's secant-sheaf method is carried through up to dimension 6). The family has dimension 16. It contains the 9-dimensional locus of squares of genus-4 Jacobians.

**A note on the word open.** Two preprints of B. Severn claim cases that this paper calls open. *Weil classes on abelian sixfolds of Weil type for Q(i) with discriminant −3* (hexagonmath.org/2610.00477, October 2026) claims that the Weil classes of the open sixfold family are algebraic. *Weil classes on every abelian sixfold of Weil type for Q(√−3)* (hexagonmath.org/2610.00387, October 2026) claims the same for every Weil sixfold over Q(√−3) and for the split Weil eightfolds over that field. Both texts are primarily AI-generated, and each says that no expert other than its author has checked it. A proof for the split Weil eightfolds over every imaginary quadratic field was released by OpenAI on 6 October 2026 and withdrawn the next day. In this paper open means that no reviewed proof exists. Nothing here uses these texts.

**Step 3: the cycle on that locus.** proved (Theorem L′); the numbers computed (Table 1). For Q(√−3) the reduced cycle Z₄(0) of section 3, five components, degree 45360, self-intersection 648, class primitive and on the boundary. For Q(i) the primitive boundary class (8; 1, 0) has degree 13440 and a tame effective multiple of 4 (odd rays) or 6 (even rays).

**Step 4: the remaining statement.**

**Conjecture D_n.** conjecture. For a general curve C of genus n the cycle Z_n of Theorem L′, in a configuration that is connected in codimension one (Theorem Q), deforms with the abelian variety over the whole split Weil family through Jac(C)⊗O_K.

D₂ for Q(√−3) is Schoen's theorem; D₂ for Q(i) is Conjecture 3 of the Gram-class note for the Weierstrass translate. D₃ would reprove Markman's theorem for these fields with an explicit effective cycle of the least possible degree and show that on split sixfolds the gauge of a Weil class equals M_B. **D₄ implies the Hodge conjecture for the Weil classes of all Weil sixfolds over Q(√−3) and Q(i), including the open family**, by Steps 1 to 3, and with it effective representatives on split eightfolds at the lower bound of Theorem C of the Gram-class note, which is inequality (1) of G23 (§1). The natural tool is the one Schoen and Markman used: semiregularity, here for a reduced, codimension-one connected union of images of products of symmetric powers.

**Step 5: the same loan in André's terms.** idea. André proved that Hodge classes on abelian varieties are motivated: they become algebraic after an auxiliary variety and its Lefschetz involution are brought in. In the slack profile this says that the level-1 catalyst ideal of every Hodge class on an abelian variety is non-empty, and the Hodge conjecture for abelian varieties says the loan can be handed back. In the open sixfold family the borrowed variety can be taken to be a 7-fold: a one-parameter family joining a general member to the 5-dimensional locus of products (Weil surface) × (Weil fourfold), on which the Weil class is a product of a divisor class and a class known to be algebraic by Markman. The Lefschetz standard conjecture for that one 7-fold would return the loan.

## 9. Conjectures and predictions

1. Conjecture D_n above; the cases to attack are D₃ (known answer for the class, new for the cycle) and D₄ (open). conjecture
2. For Q(√−3) and every n the reduced cycle Z_n(k₀) represents the primitive class on its ray (true for n ≤ 5). conjecture
3. For Q(i) and n ≥ 3 the primitive boundary class is never tame; the wall class has order a power of 2. conjecture
4. In the open sixfold family, if the Weil classes are algebraic, an effective threefold of class (7; ±3, 0) and degree 2520 exists on the very general member. This is the first class at which the integer bound and the real bound nearly agree (840 against 831.4 per unit). idea
5. On the product locus (Weil surface) × (Weil fourfold) of the open family the correlation r of product-type cycles tends to 1 only along sequences of curves on the surface whose slopes approximate a non-norm by norms, with deficit of order 1/degree², the rate of Theorem P. idea

**Sources for known facts.** Schoen, Hodge classes on self-products of a variety with an automorphism, and its addendum (Compositio 1988, 1998); Markman, Cycles on abelian 2n-folds of Weil type from secant sheaves on abelian n-folds (arXiv:2502.03415) and arXiv:2509.23403; van Geemen, Weil classes and decomposable abelian fourfolds (arXiv:2108.02087); Debarre, Ein, Lazarsfeld, Voisin, Pseudoeffective and nef classes on abelian varieties; Ceresa, C is not algebraically equivalent to C⁻ in its Jacobian; André, Pour une théorie inconditionnelle des motifs; Grothendieck, SGA 2, exposé XIII (connectedness); Beauville, Sur l'anneau de Chow d'une variété abélienne.

# Part II

## The wall skeleton of a move system: supports, multiplicities, and where the hardness of a returned loan sits

Part II takes the catalyst ideal (the loans that let small moves join two tables) and develops it. Part I develops the Gram class and the cycle gauge. The Millennium problem Part II is aimed at is P versus NP.

Every statement carries one tag: **proved**, **computed**, **conjecture** or **idea**. "Proved, given X" means the proof here is complete except that it quotes the published theorem X.

The computations are in Section 6. Their programs are not published, with one exception: the check of the Proposition of Section 6.3 is the file `chain_wall_check.py`, published beside this paper with its output `chain_wall_check.out`.

---

## 0. The abstraction in one page

The starting object: two tables u, v with the same report may be impossible to join by moves from a set B, and become joinable when a loan w is added to both and handed back. The loans that work form a monomial ideal Cat_B(u, v), and its least degree is the catalyst cost κ_B(u, v).

The catalyst ideal mixes two questions: *which rows* may be lent, and *how many copies* of each. This paper separates them.

- **Which rows** is answered exactly by a combinatorial object, the **wall skeleton** of B: the sets of cells that tables cannot leave (walls), each with the lattice of the moves inside it. A loan on a given set of rows exists, for some numbers of copies, exactly when one residue class (the **wall class** of the pair) vanishes at the wall generated by those rows. This is a closure and one lattice membership: polynomial time. (Theorem S.)
- **How many copies** is where everything hard is. The word problem for commutative semigroups is complete for exponential space; its three natural softenings (lend the words' own letters, compare multiples, pass to the radical) are all decided by the skeleton in polynomial time (Theorem R); deciding whether k copies of one given letter suffice is complete for polynomial space (Theorem M). In the language of the semigroup algebra: **the skeleton is the reduced structure, the multiplicities are the nilpotents, and all the hardness is in the nilpotents**. By Theorem A of Section 1, which rests on the Steinitz lemma, the nilpotents are killed by (x_1⋯x_n)^{2Δr}: they are the boundary layer.
- For a reduced system the catalyst ideal is given by the skeleton alone: loans are sets of distinct rows that leave every separating wall, and one copy of every row always suffices (Theorem C). This is "one unit of slack" as a theorem about all reduced systems; binary cycle models and K(2,3) are reduced, K(3,3) and K(4,6) are not.
- The same split explains what degree is in algebraic proof complexity: the Nullstellensatz degree of a binomial derivation is the number of copies of one letter, the blank, that must be lent (Theorem N1), and polynomial calculus is the same with the blank allowed to stand for any letter (Theorem N2). The skeleton is blind to that number. Degree lower bounds are nilpotency orders.

Computed with it: in the K(4,6) example 952 of the 1008 possible single rows are excluded as loans at every multiplicity by a closure computation; the catalyst ideal has ten generators x_c² that the degree-one search could not see, so the two-row-move ideal of K(4,6) is not radical; on the planar doubling chain S_2 no loan built on one new row works at any scale. Proved for every length (Section 6.3): on the chain S_L with L ≥ 2 one new row never passes the support test and two new rows always do, so the support cost is 2 and does not grow.

The same skeleton exists for algebraic cycles, and the walls there are the boundary rays of the round cone of Part I (Section 8).

---

## 1. Setting

A **presentation** is a finite set B of relations a_ρ = b_ρ between words in commuting letters 1..n, that is pairs (a_ρ, b_ρ) of vectors in N^n. A relation may be applied to a word Z when Z ≥ a_ρ, giving Z − a_ρ + b_ρ, and in the other direction. Write u ~ v when a chain of applications joins u and v. In ring language J_B = (x^{a_ρ} − x^{b_ρ}) and u ~ v ⇔ x^u − x^v ∈ J_B. Δ is the largest exponent in a relation.

Tables are the case where the letters are the cells (row types), a word is a table, and the relations are moves b = b⁺ − b⁻ with disjoint supports. Relations whose two sides share letters ("a move that needs other rows present") are allowed here, because pebbling needs them (Section 5).

The catalyst ideal and the catalyst cost: Cat_B(u, v) = { w : u + w ~ v + w }, κ_B(u, v) = its least degree. They come from an earlier note of this project on the catalyst ideal. That note is not published, and its proofs are not repeated here. We call it the catalyst note and keep its labels. Its results used below: Proposition 1 (κ is the least overdraft of a free walk), Theorem A (a walk exists within 2Δr of the box spanned by u and v, r being the rank of the lattice of moves, so (x_1⋯x_n)^{2Δr} multiplies the lattice ideal into J_B), Theorems B and B′ (quoted in Section 4) and Theorem E (for a binary graph model the lattice L of all moves modulo the two-row moves is free on the cliques with at least three vertices; the class of u − v in this quotient is the clique class). We also use the ray lemma κ(ku, kv) ≤ κ(u, v): a loan that joins u and v joins ku and kv, one copy at a time.

---

## 2. Definitions

For a set σ of letters let B_σ be the relations with both sides supported in σ, and Λ_σ = the lattice generated by the vectors a_ρ − b_ρ, ρ ∈ B_σ.

**Definition 1 (wall).** A set σ of letters is **closed**, or a **wall**, if for every relation: one side is supported in σ ⇔ the other side is. The intersection of closed sets is closed, so every set S has a **closure** cl(S), computed by adding the support of the other side of any relation one of whose sides is already inside, until nothing changes.

**Definition 2 (wall skeleton).** Sk(B) = the poset of closed sets σ, each with its lattice Λ_σ. For σ ⊆ τ, Λ_σ ⊆ Λ_τ.

**Definition 3 (wall class).** For words u, v and a closed σ containing both supports,

    ω_σ(u, v) = the class of u − v in Z^σ / Λ_σ.

**Definition 4 (support cost).** With U = supp u and V = supp v,

    κ_supp(u, v) = min { |W| : W ∩ (U ∪ V) = ∅ and some multiple of ω_σ(u, v) is 0, where σ = cl(U ∪ V ∪ W) }.

Geometric meaning. proved. The zero set of J_B is the disjoint union, over the closed sets σ, of the pieces {p : supp p = σ, p^{a_ρ} = p^{b_ρ} for ρ ∈ B_σ}, each a group Hom(Z^σ/Λ_σ, k^*) of torus translates. (A point with support τ violates a relation with exactly one side supported in τ; and if τ is closed the all-ones point of τ is a solution.) So the skeleton is the stratification of the binomial scheme by coordinate strata, and Λ_σ is the lattice of the stratum σ. This is the cellular decomposition of Eisenbud and Sturmfels read on points.

For two-row moves on a binary graph model, at the top wall (σ = all cells) the wall class is the clique class (Theorem E of the catalyst note). The skeleton extends the clique class from the top to every wall.

---

## 3. The support theorem

**Lemma 1 (confinement).** proved. If σ is closed and Z is supported in σ, every word reachable from Z is supported in σ, and the chain uses only relations of B_σ.

*Proof.* A relation applicable to Z has one side ≤ Z, so supported in σ, so its other side is supported in σ. ∎

**Lemma 2 (pumping).** proved. Let S be a set of letters, σ = cl(S), reached from S in s closure steps. For every M the word K·1_S with K = M(Δ+1)^s is joined to a word t ≥ M·1_σ.

*Proof.* Induction on the closure steps S = σ_0 ⊂ σ_1 ⊂ … ⊂ σ_s = σ, where σ_{j+1} adds the support of side b of a relation whose side a is supported in σ_j. If K·1_S ~ t' ≥ M(Δ+1)·1_{σ_j}, apply that relation M times: each application removes at most Δ from a letter of σ_j, so every letter of σ_j keeps at least M, and every new letter receives at least M. ∎

**Theorem S (support theorem).** proved; the constant in 3 uses Theorem A of the catalyst note (not published). Let u, v be words, U = supp u, V = supp v, and let S be a set of letters with U ∪ V ⊆ cl(S) = σ. The following are equivalent:

1. some loan w supported in S joins u and v (u + w ~ v + w);
2. ω_σ(u, v) = 0;
3. K·1_S is a catalyst for every K ≥ 3Δ·rank(Λ_σ)·(Δ+1)^s (2Δ in place of 3Δ when the two sides of every relation have disjoint supports).

*Proof.* 1 ⇒ 2: u + w is supported in U ∪ S ⊆ σ, so by Lemma 1 the chain to v + w uses relations of B_σ only, and u − v is a sum of their vectors. 2 ⇒ 3: write u − v as a signed sum of vectors of B_σ; by Theorem A of the catalyst note applied to the system (σ, B_σ) there is a free walk from v to u inside Z^σ whose overdraft is at most 2Δ·rank(Λ_σ) in each letter (for relations with shared letters, add Δ for the context, which gives 3Δ·rank), so w_0 = that multiple of 1_σ is a catalyst supported in σ. By Lemma 2, K·1_S ~ t ≥ w_0. Then u + K·1_S ~ u + t = (u + w_0) + (t − w_0) ~ (v + w_0) + (t − w_0) = v + t ~ v + K·1_S. 3 ⇒ 1 is trivial. ∎

**Corollaries.** proved.

- *Self-loans.* Taking S = U ∪ V: u and v are joined after lending copies of their own letters ⇔ ω vanishes at cl(U ∪ V).
- *Any alphabet.* For any set W of letters: a loan using only letters of W and letters of u and v exists ⇔ ω vanishes at cl(U ∪ V ∪ W). Polynomial time in the size of the presentation: a closure (at most n rounds over B) and a Hermite normal form.
- *The radical of the catalyst ideal.* The squarefree monomials x^W (W ⊇ U ∪ V) some power of which lies in Cat_B(u, v) are exactly those with ω_{cl(W)}(u, v) = 0. So the radical of Cat_B(u, v) : (x\^{u+v})\^∞ is read off the skeleton.
- *Exclusion at every multiplicity.* If ω does not vanish at cl(U ∪ V ∪ {c}), then no loan made of copies of the letter c and copies of letters of u and v works, whatever the numbers of copies.

When S does not generate the letters of u and v (the extreme case S = ∅ is the plain word problem) the theorem gives only the necessary condition 1 ⇒ 2 at cl(U ∪ V ∪ S). That is the hard regime, and it is entirely a question about numbers of copies.

**Theorem T (a lower bound that survives scaling).** proved. For every k ≥ 1,

    κ_B(k·u, k·v) ≥ κ_supp(u, v),      so      κ_supp(u, v) ≤ inf_k κ_B(ku, kv) ≤ κ_B(u, v).

*Proof.* If w is a catalyst for (ku, kv), put W = supp(w) ∖ (U ∪ V). The chain stays in σ = cl(U ∪ V ∪ W) and uses B_σ, so k(u − v) ∈ Λ_σ. ∎

The ray lemma shows that the catalyst cost is bounded along rays, and Proposition 1 of the catalyst note that its real relaxation is zero, so no linear programme bounds κ below. Theorem T is a lower bound of a different kind, valid at every scale: its certificate is a wall that contains the loan and still separates the pair.

---

## 4. The three soft word problems, and where the hardness is

**Theorem R.** proved. Let u, v be words, U, V their supports.

1. (*Radical.*) Over a field of characteristic 0, x^u − x^v lies in the radical of J_B ⇔ cl(U) = cl(V) = σ and ω_σ(u, v) = 0 ⇔ u and v are joined after lending copies of letters of u only, and also after lending copies of letters of v only.
2. (*Stable.*) k·u ~ k·v for some k ≥ 1 ⇔ cl(U) = cl(V) = σ and some multiple of ω_σ(u, v) is 0. In that case k·u ~ k·v for every sufficiently large multiple k of the order of ω_σ(u, v).
3. (*Reduced presentations.*) If J_B is radical then u ~ v ⇔ cl(U) = cl(V) = σ and ω_σ(u, v) = 0.

Each right-hand side is decided in polynomial time.

*Proof.* 1. By the Nullstellensatz and the description of the zero set in Section 2, x^u − x^v is in the radical ⇔ it vanishes on every stratum. On the stratum of a closed τ: if exactly one of U, V lies in τ it does not vanish (all-ones point); if neither does, it vanishes; if both do, it vanishes on Hom(Z^τ/Λ_τ, k^*) ⇔ u − v ∈ Λ_τ, since characters separate the points of a finitely generated abelian group in characteristic 0. "U ⊆ τ ⇔ V ⊆ τ for all closed τ" says cl(U) = cl(V); and Λ_τ grows with τ, so the last condition for all τ ⊇ U ∪ V is the condition at the least one. The second equivalence is Theorem S with S = U and with S = V (if a loan in N^U exists then V ⊆ cl(U) by Lemma 1, and symmetrically).

2. ⇒: a chain from ku to kv stays in cl(U) and reaches support V, and conversely; and k(u − v) ∈ Λ_σ. ⇐: replacing u, v by multiples, assume ω_σ(u, v) = 0. By part 1 there are catalysts w ∈ N^U and w' ∈ N^V; choose K with Ku ≥ w and Kv ≥ w'. Walk through the words (2K+1−j)u + jv, j = 0..2K+1. To pass from j to j+1 one u must become a v in the presence of (2K−j)u + jv, which contains Ku ≥ w when j ≤ K and Kv ≥ w' when j ≥ K. So (2K+1)u ~ (2K+1)v, and the same for every larger number of copies.

3. If J_B is radical, u ~ v ⇔ x^u − x^v ∈ J_B = rad J_B, and part 1 applies (the argument of part 1 is over the algebraic closure; membership in J_B does not depend on the field for these ideals in characteristic 0). ∎

**Theorem C (the catalyst ideal of a reduced system; one unit of slack).** proved. Say a wall τ **separates** u from v if it contains exactly one of the two supports, or contains both with ω_τ(u, v) ≠ 0. For every presentation,

    Cat_B(u, v) ⊆ { w : supp(w) is not contained in any wall that separates u from v },

and if J_B is radical this is an equality. So for a reduced system:

1. Cat_B(u, v) is generated by squarefree monomials: minimal loans are sets of distinct rows, one copy each;
2. κ_B(u, v) is the least number of cells needed to leave every separating wall, a number read off the skeleton;
3. if u − v ∈ ZB, the all-ones table is a catalyst. So I_{ZB} = J_B : (x_1⋯x_n), one saturation step, and any two words with u − v ∈ ZB are joined by a walk that never goes below −1 in any letter.

*Proof.* x\^w·(x\^u − x^v) vanishes at a point p of the stratum τ ⇔ p^w = 0 or p^u = p^v. By the proof of Theorem R(1), x^u − x^v is not identically zero on the stratum τ exactly when τ separates, and p^w = 0 on that stratum ⇔ supp(w) ⊄ τ. So x\^w(x\^u − x^v) vanishes on the zero set of J_B ⇔ supp(w) leaves every separating wall; that is membership in the radical, which gives the inclusion always and the equality when J_B is radical. For 3: the only wall containing all cells is the top one, where ω = 0. ∎

So "one unit of slack", the shape of our three-way table theorem (M026), holds for every reduced system, and the squares x_c² of Section 6 are exactly the failure of reducedness. With the published radicality results (Kahle, Rauh and Sullivant: binary N-cycles, N ≥ 4, and K(2,3); their global Markov ideal is generated by the binomials of the saturated separation statements, which are the two-row moves):

**Corollary (one unit of slack for cycles).** proved, given that theorem. For the binary N-cycle model and for K(2,3), any two tables with the same report are joined by two-row moves after one copy of every row is lent to both, and the cost κ of every pair is the least number of cells leaving all separating walls.

The reduced statement is the classical structure of separative commutative semigroups (a semilattice of cancellative semigroups: the semilattice is the poset of walls and the groups are Z^σ/Λ_σ), made effective. What is added here is the reading in terms of loans: **the radical is exactly the equivalence "joined after lending the words' own letters"**.

**Corollary (the hardness is in the nilpotents).** proved, given Mayr–Meyer and Theorem A of the catalyst note (not published). The word problem u ~ v for commutative semigroup presentations is complete for exponential space. Its three softenings in Theorem R are in polynomial time. So every hard instance is a pair with x^u − x^v in the radical of J_B and not in J_B: a nilpotent of the semigroup algebra k[x]/J_B. By Theorem A of the catalyst note, (x_1⋯x_n)^{2Δr}·rad(J_B) ⊆ J_B (the radical lies in the lattice ideal of ZB, which that power multiplies into J_B): **the nilradical is supported in the boundary layer**, and Theorem B of that note (padded words are easy) is the statement that padding kills the nilpotents.

**Theorem M (how many copies is hard).** proved, given the theorem of Chan, Lauria, Nordström and Vinyals (2015) that deciding the reversible pebbling price of a graph is complete for polynomial space. The problem

    MULT: given a homogeneous presentation (both sides of every relation have the same number of letters),
          words u, v, a letter e with U ∪ V ⊆ cl({e}), and k in unary: is k·e a catalyst for (u, v)?

is complete for polynomial space, although by Theorem S "is K·e a catalyst for some K" is in polynomial time. It stays hard for presentations with all exponents 0 or 1.

*Proof.* In polynomial space: every word reachable from u + k·e has |u| + k letters, so reachability is a search through words of polynomial size. Hardness: Section 5, Proposition (pebbles are loans); the presentation there is homogeneous with exponents 0 and 1, and cl of the blank is everything. ∎

So the complexity of the returned loan has three levels:

| Question | Complexity |
|---|---|
| is there a loan on these rows, for some numbers of copies | polynomial time (Theorem S) |
| do k copies of this row suffice, k in unary | complete for polynomial space (Theorem M) |
| no loan at all: u ~ v | complete for exponential space (Mayr–Meyer) |

Theorem B′ of the catalyst note (the dial) is the third row turning into the first as the loan grows past n(2r+1)Δ′ letters in all, Δ′ being the largest exponent of the presentation.

---

## 5. Degree is the number of copies of the blank

Let B be any presentation (not homogeneous). Add one letter 0, the **blank**, and homogenize: B^h replaces a = b by 0^{D−|a|}·a = 0^{D−|b|}·b with D = max(|a|, |b|).

**Theorem N1 (Nullstellensatz degree is a loan of blanks).** proved. For words u, v and d ≥ max(|u|, |v|) the following are equivalent, over any field:

1. x^u − x^v = Σ g_ρ·(x^{a_ρ} − x^{b_ρ}) with every product of degree ≤ d;
2. u and v are joined by a chain in which every word has at most d letters;
3. 0^{d−|u|}·u ~ 0^{d−|v|}·v under B^h.

So when |u| = |v|, the Nullstellensatz degree of x^u − x^v over B is |u| + (the least number of blanks that catalyse (u, v) under B^h).

*Proof.* 2 ⇔ 3: words with at most d letters correspond to words with exactly d letters, blanks filling the difference, and applications of relations correspond. 1 ⇔ 2: on the graph whose vertices are the monomials of degree ≤ d and whose edges are the products m·(x^a − x^b) of degree ≤ d, the span of the edges is the space of functions with sum zero on every connected component. ∎

**Theorem N2 (polynomial calculus: the blank is a wildcard).** proved. Polynomial calculus derives x^u − x^v from B in degree d ⇔ u ≈_d v, where ≈_d is the least equivalence relation on words with at most d letters that contains the applications of relations and satisfies: if m ≈_d m' and both have at most d − 1 letters, then m·x_i ≈_d m'·x_i for every letter i. In blanks: whenever 0·P ≈ 0·Q has been established, i·P ≈ i·Q follows for every letter i.

*Proof.* Let W be the span of the differences of ≈_d-equivalent words. W is contained in the derivable set by induction on the generation of ≈_d. Conversely the axioms lie in W, and if p ∈ W has degree ≤ d − 1 then x_i·p ∈ W: the words m with at most d − 1 letters and m·x_i in a given class form a union of sets (class ∩ words with at most d − 1 letters), on each of which the coefficients of p sum to zero because p has no words with d letters. ∎

With signs in the relations, N1 is the Tseitin theorem of an earlier note of this project on proof complexity (Nullstellensatz degree = a walk width), and N2 is its closure family. That note is not published; we call it the proof-complexity note. Here N1 and N2 are statements about every binomial system. For binomial systems these are in the tradition of the Laurent proofs of Buss, Grigoriev, Impagliazzo and Pitassi, and Proposition 1 of the catalyst note (cost = overdraft of a free walk) is the same statement for the letters of the table in place of the blank.

**Proposition (pebbles are loans).** proved. Let G be a directed acyclic graph with sink z. Take a letter for every vertex and a blank 0, and the relations

    0·x^{pred(v)} = x_v·x^{pred(v)}      for every vertex v

(a blank becomes a pebble on v, or back, when all predecessors of v carry pebbles). Then 0^k ~ 0^{k−1}·x_z ⇔ G has a reversible pebbling with at most k pebbles that starts empty and ends with one pebble, on z. So (k−1) blanks catalyse the pair (0, x_z) exactly when k is at least the persistent reversible pebbling price, and by N1 this number is a Nullstellensatz degree (the theorem of de Rezende, Meir, Nordström and Robere, as an instance).

*Proof.* A word with k letters is a multiset of pebbles and unused pebbles; the relations are the reversible pebbling rules. A chain through multisets gives a chain through sets with no more pebbles (a second pebble on a vertex is never needed). The visiting and the persistent prices differ by the standard one-vertex gadget, so either is complete for polynomial space. ∎

In this instance cl({0}) is everything and the wall class vanishes, so the skeleton says only "some number of blanks works". The whole content of pebbling price, and so of Nullstellensatz degree, is a multiplicity. That is the sense of the summary: **the skeleton is blind to degree; degree lower bounds are nilpotency orders of the blank**.

---

## 6. Computed

All searches are complete enumerations unless a limit is stated. "Fails the support test" is rigorous at every multiplicity (non-membership in Λ_σ is checked modulo the prime 2147483629, and non-membership modulo a prime implies non-membership over Z). "Passes" means membership modulo that prime; it was then confirmed by an explicit chain of moves wherever a confirmation is listed.

## 6.1 K(4,6), the 24-row pair (two-row moves)

computed. The programs are not published.

- cl(U) = U, cl(V) = V, cl(U ∪ V) = U ∪ V (16 rows) and no move is supported inside: the wall class at this wall is u − v itself. Lending the two tables to themselves never helps, and k·U is never joined to k·V.
- Of the 1008 other rows, **952 fail the support test**: none of them can be the one new row of a loan, with any number of copies and any copies of rows of U and V.
- 56 pass. Twelve of them pass the stricter test V ⊆ cl(U ∪ {c}) and U ⊆ cl(V ∪ {c}):

      (X,Y,Z,T; H) = (1,1,1,*; 000000), (0,1,1,*; 010001), (0,0,1,*; 111001), (1,1,0,*; 000011), (0,1,0,*; 001011), (0,0,0,*; 011111),   T = 0 or 1.

  Each pairs the right word of one of the eight groups of the tables with the complement of that group's left word.
- (0,0,1,*; 111001) are the two single-row catalysts that the catalyst note found by trying all 1024 single rows. **Each of the other ten is a catalyst as two copies and is not a catalyst as one copy**: for nine of them a chain of 127 to 296 two-row moves was found and the one-copy component was enumerated completely (61 to 279 tables) without reaching the target; the tenth, (1,1,1,0; 000000), follows from (1,1,1,1; 000000) by the flip of T, which exchanges the two tables.

**Corollary.** proved from the computation. Cat(U, V) for K(4,6) contains x_c for exactly two rows and x_c² for ten further rows with x_c not in it. Hence the ideal generated by the two-row moves of the binary K(4,6) model is not radical. (If J is radical so is J : f.)

## 6.2 Smaller models

computed. The program is not published. For each pair: rows outside U ∪ V that pass the support test, and the least loan found for each.

| Pair | new rows passing / all | one copy | two copies, not one | one copy + lent rows of U, V | never |
|---|---|---|---|---|---|
| 4-cycle, forced quartic | 8 / 8 | 8 | 0 | 0 | 0 |
| 5-cycle, forced quartic | 24 / 24 | 24 | 0 | 0 | 0 |
| K(2,3), forced quartic | 16 / 24 | 16 | 0 | 0 | 8 |
| K(2,3), forced quintic | 16 / 23 | 16 | 0 | 0 | 7 |
| K(3,3), forced sextic | 16 / 54 | 4 | 2 (111\|000, 111\|001) | 10 (one lent row) | 38 |
| chain S_1, forced pair | 2 / 56 | 0 | 0 | 2 (three lent rows) | 54 |

In every line, every row that passed was confirmed as a loan and every row that failed is excluded for all multiplicities. The K(2,3) quintic line settles the 192 forced quintic pairs left open in the price list of the catalyst note at cost one for the sampled pair. K(3,3) has square generators: its two-row-move ideal is not radical, in agreement with the published theorem of Kahle, Rauh and Sullivant (Positive margins and primary decomposition, 2014) that the global Markov ideal of K(3,3) is not radical; the cycles and K(2,3), radical in their table, show no squares.

**Corollary (cycles and K(2,3): connectivity without enumeration).** proved, given the same theorem of Kahle, Rauh and Sullivant. For those models two tables are joined by two-row moves ⇔ their supports have the same closure σ and their difference lies in Λ_σ. So connectivity of two given tables is decided in time polynomial in the number of cells, with no enumeration of the fibre.

**Theorem R(3) checked.** computed. The program is not published. For the 4-cycle the skeleton test (same closure, wall class zero) agrees with brute-force connectivity on every compared pair of tables with up to 6 rows (49,648 pairs at 6 rows, 288 of them not joined), and for the 5-cycle up to 4 rows (67,880 pairs, 40 of them not joined) and K(2,3) up to 4 rows (41,164 pairs, 456 of them not joined). For K4 with the two-row and triangle moves, where no radicality theorem is quoted, the test also agrees on every compared pair up to 6 rows (2760 pairs at 6 rows, 1624 of them not joined). There is no disagreement in any run. So for the cycle models the question "are these two tables joined by two-row moves" is a closure and a lattice membership.

**Counting.** computed, from the enumeration of fibres made for the catalyst note. The fibres of the 4-cycle that two-row moves fail to connect number 8, 64, 288, 960 at 4, 5, 6, 7 rows, which is 8·C(N+3, 7): each of the 8 forced quartic pairs stays separated exactly after adding rows from its own 8 cells, and is joined by one copy of any of the other 8. For K4 with all moves of degree 4 the numbers 40, 240, 800, 2000 at 6 to 9 rows are 40·m²(m²−1)/12 with m = N − 4. The disconnected fibres are a fraction of order 1/N of all fibres in the first case.

## 6.3 The planar doubling chain

Moves: all two-row moves and the frozen triangle moves. computed. The programs are not published.

- S_1 (64 cells): the two rows 010110 and 110110 (order t, x0, x1, a0, b0, w0) pass. So κ_supp(S_1) = 1, while κ(S_1) = 2 (computed in the catalyst note).
- S_2 (1024 cells): **no single row passes.** With one new row at most one of the two triangles {t, a_i, b_i} acquires a full subcube inside the closure (56 rows open one triangle, 968 open none), and the clique class needs both. By Theorem T: for every k, the tables k·A and k·B are not joined by any loan consisting of copies of one new row together with any copies of rows of A and B.
- Pairs of new rows do pass (2,028 found in a run that stopped after 576 of the 1,024 first rows), for example {0000000000, 0000110110} in the order t, x0, x1, x2, a0, b0, w0, a1, b1, w1. So κ_supp(S_2) = 2.
- On that support, loans of i copies of the first and j copies of the second fail for all i, j ≤ 3 (complete enumeration at (3, 3), 55,781 tables; smaller loans fail a fortiori). So a catalyst on this support has more than three copies of one of the two rows, or needs rows of the tables as well.
- It needs rows of the tables, and then four rows are enough: lend one copy of 0000000000, one copy of 0000110110 and two copies of the row 0000100100 of table B; the two tables are then joined in 25 moves. With one self-lent row (one copy of any row of A or B) and (1, 1) or (2, 2) copies of the two new rows there is no loan (complete enumerations). So 2 ≤ κ(S_2) ≤ 4.
- Every row that opens triangle i has (x_i, x_{i+1}, a_i, b_i, w_i) = (1, 0, 1, 1, 0). One row cannot open two consecutive triangles.
- S_3 (16,384 cells): **no single row passes.** 1256 rows open one triangle, 12 rows open two (triangles 0 and 2), none opens all three. So κ_supp(S_3) ≥ 2, and again no loan built on one new row works at any scale.

**The chain in coordinates.** S_L has the vertices t, x_0, …, x_L and a_i, b_i, w_i for i < L. The set {x_i, a_i, b_i, w_i} is complete, and a_i, b_i are also joined to x_{i+1} and to t. The *state* of a row at gadget i is the pair (a_i, b_i). A two-row move flips, in both of two rows, a union of components of the graph induced on the positions where they differ. A frozen triangle move replaces the four even rows of a subcube on a triangle by its four odd rows, or back. A subcube consists of the eight rows that agree with a given row outside the triangle, and a row is even or odd with the number of ones it has on the triangle. Put m_k = 2^{L−1−k} for k < L and m_L = 1, and write [r, τ] for the row r with t set to τ. Table A_L consists of m_k copies of [R_k, 0] and m_k copies of [Q_k, 1] for k = 0, …, L, and table B_L of m_k copies of [R_k, 1] and m_k copies of [Q_k, 0], where

- R_k has x_j = 1 for j ≤ k and x_j = 0 for j > k, and (a_i, b_i, w_i) = (1,1,1) for i < k, (0,0,0) for i = k, (0,1,0) for i > k;
- Q_k has all x_j and all w_i equal to 0, and (a_i, b_i) = (1,0) for i < k, (0,1) for i ≥ k.

The **slab** is the set of the 2·4^L rows with all x_j and all w_i equal to 0. A slab row is a value of t and a **profile**, the list of its states. Let z be the zero row and c the slab row with t = 0 and all states 11. Neither is a row of A_L or B_L. For L = 2 they are the pair displayed above.

**Proposition (two new rows on every chain).** proved. For every L ≥ 1 the wall σ = cl(U ∪ V ∪ {z, c}) contains the slab, and A_L − B_L lies in Λ_σ. So κ_supp(S_L) ≤ 2 for every L.

*Proof.* *Step 1, exchange.* Two slab rows with the same t differ only at positions a_i, b_i, and no edge joins a_i or b_i to a_j or b_j with j ≠ i. So every component of the graph induced on the differing positions lies in one gadget, and exchanging the states of the two rows at any set of gadgets is a two-row move.

*Step 2, the slab at t = 0.* The rows z, [Q_0, 0], [Q_L, 0] and c have the constant profiles 00, 01, 10 and 11, and the two middle ones are rows of B_L. An exchange of z with one of the other three puts in σ every row with t = 0 that has a given state at one gadget and 00 elsewhere. A row with t = 0 and states other than 00 exactly at the gadgets of a set I and at one further gadget i comes, by an exchange at i, from the row with the same states on I and 00 elsewhere and the row with the same state at i and 00 elsewhere. By induction on the number of states other than 00, every slab row with t = 0 is in σ.

*Step 3, the slab at t = 1.* The rows [Q_0, 1] and [Q_L, 1] belong to A_L and give, by Step 1, all profiles with every state 01 or 10. Fix a gadget i and states β, each 01 or 10, at the other gadgets. The four rows with (t; state at i) = (0; 00), (0; 11), (1; 01), (1; 10) and β elsewhere are the even rows of a subcube on the triangle {t, a_i, b_i}, and they are in σ. The frozen move puts the odd rows in σ, among them (1; 00) and (1; 11) with β elsewhere. A row with t = 1 and a state 00 or 11 at two or more gadgets, one of them i, comes by an exchange at i from the row with 01 at i in its place and the row with its state at i and 01 elsewhere. By induction on the number of such gadgets, every slab row is in σ.

*Step 4, membership.* Let y_k be the profile of R_k: 11 for i < k, 00 at i = k, 01 for i > k. The rows [R_k, 0] and [y_k, 1] differ at t, at x_0, …, x_k and at the w_i with i < k. No neighbour of t is among these positions, so flipping t in both rows is a two-row move, [R_k, 0] + [y_k, 1] → [R_k, 1] + [y_k, 0], and its four rows are in σ. Subtract m_k times this move, for each k, from

    A_L − B_L = Σ_k m_k·([R_k, 0] − [R_k, 1]) − Σ_k m_k·([Q_k, 0] − [Q_k, 1]).

What remains is ξ = Σ_k m_k·([y_k, 0] − [y_k, 1] − [Q_k, 0] + [Q_k, 1]), supported in the slab. Count the states at gadget i over the rows of ξ with t = 0: the state 11 comes from the y_k with k > i, 00 from y_i and 01 from the y_k with k < i; with the opposite sign, 10 comes from the Q_k with k > i and 01 from the Q_k with k ≤ i. Since the sum of the m_k over k > i is m_i, the count is m_i·(00 + 11 − 01 − 10), and over the rows with t = 1 it is the negative. A frozen move on {t, a_i, b_i} inside the slab, even rows minus odd rows, has exactly this count at gadget i and count zero at every other gadget. So ξ minus m_i such moves for each i has all counts zero, at t = 0 and at t = 1. Modulo the exchange moves of Step 1, a slab row is the sum of the L rows with the same t that keep one of its states and have 00 elsewhere, minus L − 1 copies of the row with that t and all states 00. Hence a vector on the slab with all counts zero is an integer combination of exchange moves. Every move used has its rows in σ. ∎

computed (`chain_wall_check.py`, with its output `chain_wall_check.out`, published beside this paper). For L = 1, …, 6 Steps 2, 3 and 4 were carried out row by row. Every two-row move was tested against the graph, every frozen move as a subcube on a triangle, and A_L − B_L was reduced to zero.

**Corollary (the support cost of the chain).** proved from the closure computation for S_2 above. κ_supp(S_L) = 2 for every L ≥ 2: no wall generated by U ∪ V and at most one further row contains a multiple of A_L − B_L in its lattice.

*Proof.* Restrict every row to the positions t, x_0, x_1, x_2 and a_i, b_i, w_i for i = 0, 1. If f is a union of components of the graph induced on the set D of positions where two rows differ, then the kept part of f is a union of components of the graph induced on the kept part of D. So a two-row move restricts to a two-row move or to no change. A frozen move on a triangle of kept positions restricts to the frozen move on the same triangle. If a position of the triangle is not kept, the four even rows restrict to the same rows as the four odd rows. The rows of A_L and B_L restrict to the rows of A_2 and B_2. Hence, for a row r of S_L, the restriction of cl(U ∪ V ∪ {r}) lies in the wall of S_2 generated by the rows of A_2, B_2 and the restriction of r. By the computation for S_2, which runs over all 1024 rows, that wall contains a full subcube on at most one of the triangles {t, a_0, b_0} and {t, a_1, b_1}. A full subcube restricts to a full subcube. So for i = 0 or i = 1 the wall σ = cl(U ∪ V ∪ {r}) contains no subcube on {t, a_i, b_i}, and no frozen move on that triangle is supported in σ. The sum of (−1)^{t + a_i + b_i} over the rows of a table is not changed by a two-row move, because the positions of a triangle at which two rows differ lie in one component, and not by a frozen move on another triangle, which shares at most two positions with this one. So this sum vanishes on Λ_σ. On A_L − B_L it is 2^{L+2−i}, which is eight times the clique class at the triangle. So no multiple of A_L − B_L lies in Λ_σ, and the proposition gives the equality. ∎

**Conjecture C1 is false.** It read: κ_supp(S_L) ≥ L/2 for all L, on the data κ_supp = 1, 2 and at least 2 for L = 1, 2, 3. By the proposition it fails for every L ≥ 5. In the searches above a single new row never opens two consecutive triangles, but a closure is not additive in its generators: z and c together generate the whole slab. On the chain Theorem T therefore gives κ(k·A_L, k·B_L) ≥ 2 for L ≥ 2 and every k, and no bound that grows with L. The proposition is part 1 of Theorem K of J02 (A common calculus for loans, holes and gaps), and the corollary is Theorem S of J03 (Residue complexes and the next table, Section 2.2), which rests on the same computation for S_2. Both proofs are written out here so that this section can be read alone. Conjecture 2 of the catalyst note (the cost of the chain grows) is not reached this way, and it is false as well: part 2 of Theorem K of J02 joins A_L and B_L after a loan of six rows for every L ≥ 2. M014-B (One borrowed row on a planar doubling chain, Theorem 1.1) states the least number of lent rows in this move system: three for every L ≥ 2 and every scale, except four for S_2 at scale one. These two statements on the number of lent rows are not used here.

---

## 7. What the skeleton unifies in our results

| Our result | In the skeleton |
|---|---|
| The catalyst ideal Cat_B(u, v) | its radical is the set of walls where ω(u, v) vanishes (Theorem S); its non-reduced part is the multiplicities |
| The clique class (what no loan removes) | the wall class at the top wall |
| Theorems A and B of the catalyst note (padding makes the word problem easy) | the nilradical is killed by (x_1⋯x_n)^{2Δr}; padding kills the nilpotents |
| Theorem B′ of the catalyst note (the dial) | the third row of the table of Section 4 turning into the first |
| K(4,6): "exactly two rows of 1024 work" | 952 rows excluded by closure at every multiplicity; 12 rows generate the wall-level answer; 2 at one copy, 10 at two copies |
| Three-way tables, one unit of slack; I = B : (∏x) | the conclusion of Theorem C(3). Theorem C proves it for every reduced system (cycles, K(2,3)); for three-way tables it is the agreement theorem of M026 (One unit of slack connects three-way tables with fixed line sums), whose file Lean 4.35.0 and its kernel accept, with printed axiom reports that use only the three standard axioms. This bound for nonnegative tables was public before that proof, with a Lean proof of its own: satoof2, Connecting three-way contingency tables via basic moves with −1 cell relaxation, github.com/satoof2/minus-one-connectivity, first version 9 December 2026. Whether the ideal of basic moves is radical is the open question this raises |
| Forced moves give holes (the proof-complexity note); the three strata at K(3,3) | level 0 and level 1 of the same wall: the hole, the rigid pair and the joined pair differ by one row |
| Nullstellensatz degree = walk width; polynomial calculus = closure width (Theorems N and P of the proof-complexity note) | Theorems N1, N2: the number of blanks, with or without the wildcard rule |
| "Markov width does not measure proof degree" (the proof-complexity note) | they are multiplicities of different letters: rows against the blank |
| The ray lemma (cost bounded along rays) and the gauge (homogeneous) | Theorem T: the part of the cost that survives scaling is κ_supp |
| The hole on the boundary ray at the ramified prime (Part I, Theorem H₂) | a torsion wall class of order 2 on one wall: case 2 of Theorem R (Part I, Section 5) |
| Schoen's surface, Theorem G, the round cone (Part I, Section 1) | each boundary ray is a wall of the monoid of effective cycles (Section 8) |

---

## 8. The same skeleton for cycles

Replace tables by effective algebraic cycles of dimension p on a smooth projective variety X, the report by the homology class, and "joined by moves" by "in one connected component of the Chow variety". By Friedlander's theorem the catalyst ideal makes sense: Z + W and Z' + W in one component for some effective W ⇔ Z and Z' are algebraically equivalent. A **wall** is a set σ of subvarieties such that every effective cycle supported on σ deforms only to cycles supported on σ.

**Theorem D (divisors).** proved. Let λ be a class in the Néron–Severi group, Div^λ the scheme of effective divisors of class λ and W_λ = {L ∈ Pic^λ : h⁰(L) > 0}. Then the components of Div^λ correspond to the components of W_λ. Consequently:

1. an effective divisor E is a catalyst for (D, D') ⇔ O(D + E) and O(D' + E) lie in one component of W_{λ+[E]};
2. every effective divisor E such that all line bundles of class λ + [E] have sections is a catalyst for every pair of class λ (W is then a torsor under Pic⁰, which is connected): the catalyst ideal is everything at depth, as in Theorem A of the catalyst note;
3. on an abelian variety κ(D, D') = 0 for all pairs: W_λ is connected for every effective class (all of Pic^λ when λ is ample, and a translate of the pullback of Pic⁰ of a quotient otherwise). Divisors on abelian varieties have no slack at level 1, as the Gram-class note showed they have none at level 0.

*Proof.* The map D ↦ O(D) from Div^λ onto W_λ is proper with fibres projective spaces, so it induces a bijection on connected components. ∎

**Example (a wall with a forced move, cost one).** proved. Let X = P(O ⊕ M) over an elliptic curve, M of degree 0 and not torsion, with its two disjoint sections D_1, D_2. They are algebraically equivalent. The effective divisors algebraically equivalent to k·D_1 are exactly the k + 1 divisors (k−j)D_1 + jD_2, each an isolated point (the push-forward of the line bundle is a sum of the degree-0 bundles M^j ⊗ N, which have sections for k + 1 values of N only). So {D_1, D_2} is a wall with lattice 0, the wall class of (D_1, D_2) is non-zero, no multiple k·D_1 is joined to k·D_2, and no loan supported on the two sections helps. With one fibre F lent: the divisors of class D_1 + F form a P¹-bundle over Pic¹ of the curve, which is connected, so D_1 + F and D_2 + F are joined. κ = 1, and the lent fibre lies outside both supports. This is the K(4,6) example in its smallest geometric form.

**Proposition (the boundary rays are walls).** proved, from Theorem G (Part I, Section 1). On a very general Weil 2n-fold, for each boundary ray of the round cone with its form Φ_u, the set σ_u of irreducible n-folds on which Φ_u vanishes is a wall: an effective cycle whose class lies on the ray has every component in σ_u (the Gram classes of the components are positive semidefinite and add up to a class with Φ_u in its kernel), and the class is constant in a connected family. On the tame monoid of Part I the wall σ_u is the set of generators whose angles add up to the angle of u, and the wall class of the primitive class is the torsion computed in Part I, Section 5.

**The count on the cycle side.** idea. The catalyst note asks for a count that detects the first layer of algebraic equivalences and is as plain as c_T, the number of rows of a table that are 1 on all of a clique T. The class of a curve in its Jacobian is its pairing with products ω_i ∧ conj(ω_j) of two holomorphic one-forms: counts on pairs, the report. The Ceresa class, and the sign classes of Part I (Section 6), pair with products of three holomorphic one-forms through a bounding chain, which is Harris's harmonic volume, an iterated integral of length two: counts on triples, the clique class. The filtration by move degree on our side is the filtration by length of iterated integrals on that side.

**What this says about the Hodge conjecture.** idea. Hodge is the statement at level 0 (the gauge of the Gram-class note is finite). The skeleton adds the walls: by Theorem P of Part I non-split families have no lattice point on any wall, so there every cycle is strictly inside, and a loan in the sense of Section 3 (the loan of a Weil surface, Part I, Section 8) is how one moves from the open family to a split one where the walls are occupied.

---

## 9. The route to P versus NP

The route is the proof-complexity one (Cook and Reckhow: if every proof system has tautologies without short proofs then NP ≠ coNP, hence P ≠ NP), as laid out in the proof-complexity note. What this abstraction contributes, link by link:

1. **proved.** For any system of binomial equations, derivability splits into a part read off the wall skeleton in polynomial time and a part that is pure multiplicity (Theorems S, R). The first part contains everything about supports, closures, clique classes and stable equivalence.
2. **proved.** The hardness of the word problem is carried by nilpotents, and they sit in the boundary layer (Corollary of Theorem R with Theorem A of the catalyst note). The three levels are polynomial time, polynomial space, exponential space (Theorem M, given Chan–Lauria–Nordström–Vinyals and Mayr–Meyer).
3. **proved.** Nullstellensatz degree is the number of blanks lent; polynomial calculus degree is the same with the wildcard rule (Theorems N1, N2). Pebbling price is the model case. So every degree lower bound for a binomial system is a lower bound on a nilpotency order: the least j with 0\^j·(x\^u − x^v) in the homogenized ideal.
4. **proved, known tools.** Degree lower bounds give size lower bounds for Nullstellensatz and polynomial calculus (the size-degree relation used in the proof-complexity note).
5. **conjecture.** (The first link not proved; it is the frontier link of the proof-complexity note and this paper does not change its status.) Superpolynomial size lower bounds for a proof system that simulates Frege (the ideal proof system of Grochow and Pitassi) on table constraint systems that are not affine, on bounded-degree expanders. What this paper adds to that link is one exclusion and one target.
   - *Exclusion.* proved. No argument that reads only the wall skeleton (supports, closures, clique classes, stable equivalence, anything unchanged when both words are multiplied by k) can bound a proof degree from below: in the pebbling systems of Section 5 the skeleton is the same for every graph (one wall, wall class zero) while the degree is the pebbling price.
   - *Target.* A lower bound on a multiplicity that survives the reuse of lemmas. Theorem N2 shows that polynomial calculus is exactly the first such reuse (the blank may stand for any letter); stronger systems reuse more. The quantity to bound is the least number of blanks under those stronger rules.
6. **idea.** A returned loan is the semigroup form of catalytic space (Buhrman, Cleve, Koucký, Loff and Speelman): work space whose content must be restored. Theorem S says that with an unlimited loan on the right alphabet the commutative word problem falls to polynomial time; Theorem M says that a loan counted in unary is worth exactly polynomial space. The question between them, how much a loan of polynomial size is worth for a presentation with exponents 0 and 1, is the commutative, reversible model of the question whether catalytic logarithmic space exceeds logarithmic space.

What would change the picture: a method that bounds a nilpotency order from below without enumerating a fibre. The skeleton cannot do it (Section 5), linear programmes cannot (Proposition 1 of the catalyst note), and the known methods are the tangle and pebbling arguments for affine systems. The object to build next is in Section 10, item 1.

---

## 10. Conjectures and next steps

1. **A lower bound for multiplicities.** conjecture. For two-row moves on K(m,n) every minimal catalyst has all multiplicities at most 2. (Seen: squares at K(3,3) and K(4,6), nothing higher.) A proof needs the first invariant that sees the difference between x_c and x_c², which is the kind of invariant link 5 above needs.
2. **The chain.** Conjecture C1 is false (Section 6.3): the support cost of S_L is 2 for every L ≥ 2, so Theorem T gives no growing bound there. What this paper leaves open is the exact cost, 2 ≤ κ(S_2) ≤ 4, and the cost of the longer chains; both are treated in J02 (Theorem K), J03 (Section 2.4) and M014-B (Theorem 1.1).
3. **The 44 remaining rows of K(4,6)** that pass the support test only with rows of U and V lent as well: find the explicit loans (K(3,3) needed one lent row).
4. **All of Cat for K(4,6).** With the support test as a filter, the minimal generators in degrees 2 and 3 can be listed; the conjecture is that the twelve rows above generate everything up to lent rows of the tables.
5. **Walls of the Chow monoid of a Weil fourfold.** Compute the wall class of two Lagrangian cycles of the same class on a Schoen fourfold (for instance Δ + C×C against its translates and its images under the units): is the wall σ_u connected at level 1, or is there a forced move with a loan that leaves the wall?

**Sources.** Mayr and Meyer (1982), The complexity of the word problems for commutative semigroups and polynomial ideals; Eisenbud and Sturmfels (1996), Binomial ideals; Kahle, Rauh and Sullivant (2014), Positive margins and primary decomposition; Chan, Lauria, Nordström and Vinyals (2015), Hardness of approximation in PSPACE and separation results for pebble games; de Rezende, Meir, Nordström and Robere (2019), Nullstellensatz size-degree trade-offs from reversible pebbling; Buss, Grigoriev, Impagliazzo and Pitassi (2001), Linear gaps between degrees for the polynomial calculus modulo distinct primes; Buhrman, Cleve, Koucký, Loff and Speelman (2014), Computing with a full memory; Grochow and Pitassi (2018), Circuit complexity, proof complexity and polynomial identity testing; Friedlander (1991), Algebraic cycles, Chow varieties and Lawson homology.

---
