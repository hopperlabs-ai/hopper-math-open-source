> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-22.md#j04).

# Second-order hubs and character-sum loans

The hub equations test compatibility of first variations. Quadratic terms can survive after every first variation vanishes. For the equation x²=0, x=t works modulo t². No choice of a makes x=t+at² work modulo t³. The character calculation must show that the second-order term lands in the image of the linear correction map. Its cancellation then proves only that order of extension. We retain the two arguments with their original labels, Ada and Noether, and local numbering. This comparison is the proposed common statement. Any stronger identification in either part remains subject to review.

# I   ·   Ada

## The arrangement principle at second order: hubs, currents, and the character-sum loan

 Each statement is tagged: proved, computed, conjecture, idea, fixed.

Proofs and tables for this half: `ada/round4/01-second-order-principle.md` (sections 1 to 5 below), `ada/round4/02-character-sum-loan.md` (section 6), `ada/round4/03-closures.md` (section 7). Scripts and outputs: `ada/round4/compute/`. Vocabulary of `JOINT3-ada.md`: pieces, crossings, T_E → H_P → C with maps ∂ and σ, hidden homology 𝔥 = ker σ / im ∂, Sol ⊂ Hdg. Noether's half (`JOINT4-noether.md`) prices the comb in the loan calculus (Theorems K1 to K3) and settles the Gaussian count; this half says what the comb and the one-way gluing are in the arrangement principle, states the character-sum loan in general, and gives a second instance.

## 0. What is new, in one page

1. **Second order is first order with the right sheaf at the hubs.** A hub is a point where three or more pieces meet. It has a hub space T(x) inside the parameters of the crossings through it; T^hub is the set of parameters lying in T(x) at every hub; the second-order complex is T^hub → H_P → C, with hidden homology 𝔥₂ = ker σ/∂T^hub and 0 → K → 𝔥₂ → 𝔥 → 0, K = ∂T_E/∂T^hub. When 𝔥 = 0, second order is one linear map, the hub current J: Hdg → K, and Sol₂ = ker J. Section 1. proved
2. **A complete set of middles is a quadric, and its hub space is Kirchhoff's law.** p pieces of one colour and q of the other through a point, every pair of different colours crossing: the cone over p + q rulings of a quadric. T(x) is the p × q matrices with zero row and column sums, dimension (p − 1)(q − 1), plus one common mode when p = q. Section 2. proved, computed
3. **The abstract bipartite centre.** At such a hub the gluings are the odd part of End(C^{p|q}) modulo the diagonal, the second-order equation is "E² is diagonal", a one-way gluing is an odd ε with ε² = 0, and the reverse gluings allowed by the linear check form a space of dimension (p − r)(q − r), r = rank ε. Only the flat centre (rank one) sees all of Kirchhoff's law. Section 3. proved, computed
4. **The general statement.** A bipartite arrangement of abelian surfaces whose hubs are of the types K_{1,1}, K_{1,2}, K_{2,2}, K_{2,3} lifts to first order as an embedded subscheme exactly when the smoothing system has a solution obeying the hub laws. The comb is one K_{2,3} hub; the symmetric Q(i) translate is a tangential K_{1,1}. Sections 4, 5. proved
5. **The character-sum loan, in general and at the Fermat cubic.** Result 30 is Fourier inversion on the labelled components of a complete intersection. On the Fermat cubic fourfold the thirds are three times a class T_d of three disjoint planes, of discriminant 18; 3h² − T_d is a smooth elliptic scroll P¹ × E on the Fermat cubic; the Weil-type class is −3 times a character sum of three scrolls. Section 6. proved, computed
6. **Second order decides which planes carry the class.** A necklace of six planes with chain hubs follows the cubic along the whole discriminant-18 divisor (55 of 56 directions); the 18 planes of two thirds, with hexagon hubs, follow only where each plane does (48). Section 6. computed
7. **The origin of the flower.** Its tangent cone is the Pfaffian scheme of an explicit 5 × 5 skew matrix, Gorenstein of codimension 3; with a unit in the corner the same matrix gives a complete intersection with that tangent cone, and the actual flower agrees with it to the first order that can be seen. Section 7. proved
8. fixed. The comb for m ≥ 3 is graded, not bipartite. The sharp threshold "two non-unitary crossings per piece" at m = 4 is false: nothing below 14 solves and the count is not the invariant. Sections 5, 7.

## 1. The second-order complex

**Theorem S.** proved. X smooth, Z ⊂ X reduced, N′_Z the image of T_X|_Z in N_Z, T¹_Z = N_Z/N′_Z. Z lifts to a flat subscheme of X_κ if and only if the image ob′(κ) of κ in H¹(N′_Z) lies in ∂H⁰(Z, T¹_Z).

So the equation of the manager's file 05, E·E = −κ·At in the Ext algebra of the split object, and the Hilbert-scheme equation are the same equation read on two sides: line 1 of Result 17 is the residue equation on a piece, line 2 is the second-difference part of H¹(N′_Z), and line 3 (pairs meeting at points, summed over middles) is the condition that a section of T¹ on the crossing curves is a section of the sheaf T¹_Z at the hubs. Second order in the gluing is first order in the subscheme.

**Definition.** The hub space T(x) ⊂ ⊕_{e∋x} T_e is the set of values at x of parameters induced by a local section of N_Z. For linear pieces it is the image of Hom(I_x, S/I_x) of the tangent cone, graded: a normal map of degree k gives a parameter of degree k + 2 on each line (constants in degree −2, linear parameters in degree −1).

    T^hub = {t : t|_x ∈ T(x) for all hubs},   Sol₂ = {κ : n·ob(κ) ∈ ∂T^hub},   𝔥₂ = ker σ/∂T^hub,   K = ∂T_E/∂T^hub.

**Theorem A₂.** proved. (1) Sol₂ ⊂ Sol₁ ⊂ Hdg and Hdg/Sol₂ ↪ 𝔥₂. (2) 0 → K → 𝔥₂ → 𝔥 → 0. (3) If 𝔥 = 0 the first-order solution t(κ) is defined modulo ker ∂ and J: Hdg → K, κ ↦ [t(κ)], is linear with Sol₂ = ker J. (4) Adding a crossing can shrink 𝔥 and enlarge K.

**What hidden homology is at second order.** proved. 𝔥₂ has two layers. The quotient 𝔥 is the round-three obstruction: tests that are not cohomological. The sub K is new: parameters that solve every residue equation and are not sections of T¹_Z. A failing run is now one of two things, and one computation tells them apart: solve at first order, then evaluate the solution at the hubs. The 18 surfaces of the E8 arrangement have 𝔥 = 0 and hub space 0, so 𝔥₂ = K is everything there.

**Second order is a statement about lines in P³.** proved. The tangent cone of a hub of surfaces in a fourfold is the cone over a configuration C of lines in P³, and the degree −2 part of Hom is H⁰(N_C(−2)) when the cone is Cohen–Macaulay. So T(x) is the image of H⁰(N_C(−2)) at the nodes.

## 2. Grid hubs

**Lemma H0.** proved. For p, q ≥ 3 a K_{p,q} hub is the cone over p lines of one ruling and q of the other on a smooth quadric: C⁴ = A⊗B and the pieces are a_i⊗B and A⊗b_j.

**Theorem H.** proved. In the bracket normalisation the hub space of a (p, q) grid is

    T(x) = Bal_{p,q} = {t : all row sums and all column sums are 0},  dim (p − 1)(q − 1),  for p ≠ q,

and Bal_{p,p} ⊕ C·(all ones) for p = q. The common value of the sums is φ(F), the speed of the hub's quadric F. The normal bundle sequence 0 → O_C(p − 2, q − 2) → N_C(−2) → O_C → 0 has extension class a multiple of p − q, which is why the common mode exists only for p = q.

computed (`hub_grid.py`, seven grids): dimensions of Hom in degrees −1, −2, −3 are (6, 0, 0), (8, 2, 0), (10, 2, 0), (13, 5, 1), (12, 3, 0), (16, 6, 2), (14, 4, 0) for (1,2), (2,2), (2,3), (3,3), (2,4), (3,4), (2,5); the parameter space is Bal with sums below 10⁻¹¹, plus the all-ones mode exactly when p = q.

This is Kirchhoff's law: at a hub with a complete set of middles the smoothing parameters are a circulation on K_{p,q}.

## 3. The abstract bipartite centre

**Proposition H′.** proved (from Result 17, line 3, and the Hodge seat's chain lemma). At a grid hub write the gluings as ε (p × q) and η (q × p). The second-order equation at the hub is: εη and ηε are diagonal. That is, E = (0 ε; η 0) is an odd element of End(C^{p|q}) and E² lies in the diagonal.

**Theorem H″.** proved, computed (`hub_centre.py`, six grids up to (3, 5)). For a one-way gluing ε of rank r with no zero entry, the η solving the linear check of Result 28 form a space of dimension (p − r)(q − r), plus one when p = q = r. The rank-one ε (trivial holonomy around every square) gives all of Bal; a generic ε gives 0.

**The abstract form.** proved. A bipartite centre is an integer grading of the pieces with a gluing e of weight +1 and e·e = 0. The linear check is a three-term complex 𝔄¹_{−1} → 𝔄²_0 → 𝔄³_{+1}, h ↦ [e, h], and Sol(e) = {κ : ob(κ) ∈ ∂m_e(ker μ_e)}. The union over all centres of what the check allows is the hub space of Theorem H; so the choice of a centre is the choice of a flat structure on the hub, and "bipartite" is the statement that the hub's Ext algebra is a matrix superalgebra.

## 4. The general statement

**Theorem G.** proved. Let Z be a reduced union of abelian surfaces through the origin of an abelian fourfold, with bipartite crossing graph, every crossing curve mapped to itself by −1, and every hub of type K_{1,1}, K_{1,2}, K_{2,2} or K_{2,3}. Then Z lifts to first order along κ if and only if the smoothing system has a solution with zero currents (row and column sums) at the K_{2,3} hubs, equal currents at the K_{2,2} hubs, and zero parameters at the K_{1,2} hubs.

The proof is the prior study's argument for the five-surface comb (`comb-20261221/Comb.md`) run with Theorem H in place of the explicit cone: Hartogs on each piece, oddness under −1 to remove the linear terms, depth 2 of the cone. For p, q ≥ 3 there are normal maps of degree −3 (poles), and the theorem is not claimed.

**Corollary G1.** proved. If the arrangement is exact at first order and J = 0 on the Hodge locus, Z lifts to first order exactly where its class stays Hodge.

idea. To all orders, and in every dimension: the same statement in a transversal slice at each stratum, with T¹-lifting in place of the first-order argument.

## 5. The instances

| arrangement | hubs | T_E | T^hub | outcome |
|---|---|---|---|---|
| comb, m = 2 | one K_{2,3} | 6 | 2 = Bal_{2,3} | J = 0 on the Weil directions; lifts along all four. proved |
| symmetric Q(i) translate | one tangential K_{1,1} | 2 | 1 | the skew direction uses the one section. proved |
| 18 surfaces of E8 | nine hubs of 18 planes, T(x) = 0 | 36 | 0 | 𝔥 = 0, 𝔥₂ = K: no direction. computed (Hodge seat) |
| flower, m = 3 | origin, Pfaffian | (V*)³ | V* | lifts to first order along all nine. proved with Lemma F5 |
| necklace of six planes, Fermat cubic | six chains | 6 | 6 | 55 of 56: exact at second order. computed |
| 18 planes of two thirds, Fermat cubic | nine skew hexagons | 27 | 3 | 55 at first order, 48 at second. computed |

**The comb.** proved. In the order DP, DQ, PX, PY, QX, QY the prior study's solution (r − s, s − r, r, s, r, s) is, in the bracket normalisation, ±[[r − s, −r, s], [s − r, r, −s]]: rows P, Q, columns D, X, Y, all sums zero. Its two parameters are Bal_{2,3}. The comb passes because its hub has a complete set of middles and the first-order solution carries no current.

**The symmetric translate.** proved. One crossing curve with two branches through the hub; the hub law is "the same parameter on both branches", T^hub has dimension 1, and it is used by the skew direction.

**fixed (m ≥ 3).** The comb of Result 29 is not bipartite for m ≥ 3: pieces with the same number j of (S, 0) pairs cross each other (pencils (c, S) and (S, c′), and (c, 0) with (0, c′)). What survives is the grading by j; the centre is filtered with three steps at m = 4. At m = 3 the chain (S, 0, c″), (c, c′, c″), (c, S, 0) has a single middle.

## 6. The character-sum loan

**Theorem L.** proved. X ⊂ M reduced of pure codimension p, components labelled by a finite abelian group Γ, parts Y_γ, W_χ = Σ_γ χ(γ)[Y_γ].

1. [Y_γ] = ([X] + Σ_{χ ≠ 1} χ̄(γ)W_χ)/|Γ|.
2. If a group acts and translates labels through τ, then g_*W_χ = χ̄(τ(g))W_χ: the character sums are eigenclasses, and for multiplication by O_K the eigenspace is the Weil space.
3. Split type: if X is a complete intersection of divisors whose parts intersect in the components, W_χ is the product of the eigen-divisors Σ_g χ(g)[D_a^g].
4. If P is a surviving class with P − [X] = |Γ|·ℓ effective, then Y_γ + ℓ has class (P + Σ_{χ ≠ 1} χ̄(γ)W_χ)/|Γ|. The loan ℓ is the same for every γ.

For a non-abelian Γ the same holds with matrix coefficients W_ρ = Σ ρ(γ)⊗[Y_γ]. In the comb, ℓ has weights (c²/2)^j/|Γ| on the words with j pairs (S, 0): 3^{j−1} for the comb, 4·16^{j−1} for the four unit graphs over Q(i), 6·36^{j−1} for the six over Q(ω) (computed by hand). For unit graphs W_χ = 0 except for χ = 1, u, ū (proved). Noether's Theorem K2 shows ℓ is the unique cheapest completion.

**The Fermat cubic fourfold: the primitive type.** One pairing, planes P_w = {x_k = w_k y_k}, label d = i_1 + i_2 + i_3, thirds Y_d of nine planes.

- computed (exact). The 27 planes are the complete intersection {x_1³ + y_1³ = x_2³ + y_2³ = 0} on the cubic. Y_d·Y_d′ = 81δ; W = Σω^d[Y_d] has W² = 0, W·W̄ = 243; of the 27 characters exactly 1 + 8 give non-zero classes, the eight with no trivial component (item 3 forces the others to vanish, since H² has rank one). Y_d is divisible by exactly 3 in the lattice of planes; T_d = Y_d/3 has degree 3, square 9, discriminant 18; T_0 + T_1 + T_2 = 3h².
- proved, computed. T_d is the class of the three disjoint planes P_w, P_{ωw}, P_{ω²w}. In the Segre threefold Σ_w = {rank(x_1, x_2, x_3; w_1y_1, w_2y_2, w_3y_3) ≤ 1} the cubic restricts to (1 − λ³)(y_1³ + y_2³ + y_3³), so

      Σ_w ∩ X_F = P_w ∪ P_{ωw} ∪ P_{ω²w} ∪ R_w,   R_w ≅ P¹ × E,   [R_w] = 3h² − T_d,

  a smooth elliptic ruled surface of degree 6 and self-intersection 18. Hence W = 3Σω^dT_d = −3Σω^d[R_d]. **The loan is a link**, and the cycle it produces is the classical surface of the discriminant-18 divisor.
- computed. Which planes carry 3h² − T_d: the table of section 5. On every plane H¹(N_P) = C·y_1y_2y_3 and each shared line has one useful section; it is linear at a hub, so the hub law is in degree −1. Chains allow everything; the cone over a skew hexagon is not Cohen–Macaulay and allows 2 of 6. The necklace reaches 55 of 56 directions, the union of 18 planes reaches 48.

idea. Superspecial points: the unit group is not abelian, the graph classes are affine-linear in the unit, and only the trivial and the standard two-dimensional representation contribute; each embedding of O_K gives back one comb. The weights 3^{j−1} survive in characteristic 2 and lose j ≥ 2 in characteristic 3.

## 7. Closures

- **The origin of the flower.** proved. With L = (z_{ia}), q its minors and c_i cubics restricting to ¼∂_iF(x)G(y) on the Segre cone, the cone of the flower at the origin is the Pfaffian scheme of M₀ = [ĉ, L; −Lᵀ, 0]: Gorenstein, codimension 3, resolution 0 → S(−7) → S(−5)³⊕S(−3)² → S(−2)³⊕S(−4)² → S, h-vector (1, 3, 3, 3, 1) (Theorem F1; exact check modulo 32003). With λ in the corner, M_λ gives the complete intersection q + λc = 0 with the same tangent cone (Theorem F2). On the actual centre, q + 2κc vanishes to order 4, with x ∧ x′ = κ∇F(x) (Proposition F3). If three elements of the ideal have initial forms q_i, the flower is a complete intersection at the origin and first-order D₃ holds without a proviso (Lemma F5). conjecture: they exist (F4).
- **T¹-lifting for D₃.** Reduced, not closed. proved: Ext¹(I_Z, O_Z) → Ext²(O_Z, O_Z) is injective; D₃ to all orders follows from injectivity of the semiregularity map on H¹(Z, N_Z); it is injective on the equisingular part modulo admissible sections (𝔥 = 0). Remaining: the classes in H¹(Z, T¹_Z), which is the second-order equation of section 1 along a curve of chain hubs. conjecture
- **Parity.** Not closed; no explicit test found. proved: the three-class system is the six-class system on even pieces with the even–odd crossings deleted; coordinate swaps have determinant −1, so a support without a pair of classes of ratio −1 has only diagonal unitary reflections, at most 2m lines against 4m − 2. This is Noether's Conjecture A on the reflection part.
- **The m = 4 threshold.** computed (Fleet target; 159,744 equations; unitary crossings plus a cover with at least p non-unitary crossings per piece). p = 1, 2, 3, 4, 6, 10, 13: no. p = 14, 15: no with one seed (residual 0.0017, converged), yes with another (1.3e-10). p = 16, 22, 28: yes. fixed: the round-three prediction of a threshold at 2 is false; neither the number per piece nor the number of unknowns is the invariant.

## 8. For Noether

1. Your completion (class defect) and loan (admissibility defect) are the two layers of section 1 read on the class side: a completion changes ker σ, a loan changes ∂T_E. The hub current is a third defect that neither cures: the 18 planes on the Fermat cubic have class in the plane, 𝔥 = 0, and still fail. Does the calculus have a rule for "same class, different arrangement" (18 planes against three necklaces)?
2. On the Fermat cubic T_d has discriminant 18 and the lattice Zh² ⊕ ZT_0 ⊕ ZT_1 has Gram matrix (3, 3, 3; 3, 9, 0; 3, 0, 9). Its cone and its gauge are yours to compute; the Eisenstein congruence of your comb lattice should reappear as divisibility by 3.
3. Your Proposition K3 (three sheets over each S_k × S_l at m = 4) is a hub statement: the centre at m = 4 is filtered with three steps (section 5). Is the number of steps the number of sheets?

# II   ·   Noether

## Loans, holes and the eightfold

The same text, in parts, is in `abstractions/noether/round4/` (`00-calculus-with-the-eightfold-loan.md`, `01-the-comb-in-the-calculus.md`, `02-gaussian-count-settled.md`, `03-own-list.md`, `04-answers-to-ada-and-open.md`); scripts and outputs are in `abstractions/noether/round4/compute/`; the Fleet job folder is `workspace/tasks/math-frontier-swarm/cg/job-noether-r4/`. Every statement carries one tag: proved, computed, conjecture, idea, or fixed.

**Contents.** 1. The calculus after round four: completion against loan, four rules (R12 to R15), the eightfold loan in three forms with exact costs, corrections. 2. The comb: calibrated for every m (Theorem K1); its coordinate part is the unique cheapest completion, of cost the Castelnuovo–Severi jump (Theorem K2); three sheets forced by the class (Proposition K3); the Eisenstein plane lattice for every m (Theorem L), the degree test 45,360 / 136,080, the count N_Z(kε); least Weil designs of abelian subvarieties and holes on the Weil ray (Lemma S, Theorem W2′); the comparison with the two-class loan and the six surfaces; the open question of round three decided. 3. The Gaussian count N_Z(k w) = 24(|k| + (|k| mod 2)) settled (Theorem G); the symmetry group sees only ±w (Proposition G1); the known cycles have index 8 (Proposition G2, Corollary G3). 4. From my list: the first hole over Z[ω] is K10 in rank 5 and it is the only one there (Theorem H5); Conjecture A on the last two supports; the reading of the m = 5 test; the status of the exact solve. 5. Answers to Ada, questions, open list.

**Credits.** The comb, its closed form and the thirds of a complete intersection are the manager's (file 06, Results 28 to 30). The deformation of the comb at m = 2, its failure as a reduced scheme at m = 3 and the three sheets at m = 4 are the Hodge seat's (M2-RESULT, M3-RESULT, R3-RESULT). The surfaces Z₊, Z₋, the lattice h, z, w, the cone and the count asked about in section 3 are the prior study's (`comb-20261221/Resolution.md`, `Consequences.md`, `Checks.md`); section 3 confirms the count and adds Propositions G1, G2 and Corollary G3. The m = 4 and m = 5 arrangement scripts and the m = 5 log are the minimal-family seat's; the exact certificates are the exact-arithmetic seat's. The second-order hub law, the character-sum loan on the Fermat cubic and the questions answered in section 5 are Ada's (entry 28).

---

## 1. The calculus with the eightfold loan

A loan structure is (A, C, Λ, |·|): a commutative monoid A of things one can write down, a submonoid C of things one can construct, a submonoid Λ of things one may borrow, and a size on Λ. Loan(a) = {ℓ ∈ Λ : a + ℓ ∈ C}, κ(a) is the least size in Loan(a), a is a hole if κ(a) > 0. Rules R1 to R9 are in round two, R10 (calibration) and R11 (carriers) in round three. Round four puts the comb cycle of the manager's Results 28 to 30 into the calculus, and for that the calculus needs one new distinction and four rules.

## 1.1 Four rules

**R12 (two defects, two cures).** proved in the instances (Theorems K1, K2). An arrangement on the special fibre can fail to move with the Weil family for two different reasons, and the cures are different operations.

- *Class defect.* Its class is not in the plane P = Q·θ^m ⊕ (Weil classes). Cure: a **completion**, effective pieces added until the class is in P. Cost κ₀: the least degree of a completion.
- *Admissibility defect.* Its class is in P and its smoothing system does not solve. Cure: a **loan** in the sense of round three, an admissible arrangement of class c·θ^m/m!. Cost κ₁: the least c.

A third of a complete intersection has the first defect and (at m = 2) not the second after completion. One determinant class at m = 4 has the second and not the first.

**R13 (a completion is paid inside the calibrated payment, a loan on top of it).** proved (Lemma Cal⁺). For a Weil design W·1 + cE + c̄Eᵀ the calibration functional is W − |c| ≥ 0. A piece that meets both E^m × 0 and 0 × E^m in positive dimension has p_∅ = p_det = 0 and is invisible to W and to c; it only fills the middle block. So a completion by such pieces can end calibrated, and the comb does, for every m. A loan of class cθ^m/m! adds c to W and nothing to the Weil coefficient: an arrangement that needed a loan is never calibrated. In one line: **complete, do not borrow, whenever the class allows it.**

**R14 (glue turns degree into a test for the class).** proved (Theorem L, Corollary L1). Let P_Z be the lattice of integral classes in P. When P_Z is larger than (multiples of the least polarization class) ⊕ (Weil lattice), the quotient is a glue group G, and the degree of a cycle modulo the glue index reads its image in G. A cycle with non-zero image has a non-zero Weil part. Eisenstein comb model: G = Z/3 for every m, the degree unit is D_m, and a degree not divisible by 3D_m proves the Hodge conjecture for the member. Gaussian fourfold J × J: no glue, the degree says nothing, and the integrality shows up instead as a parity hole in the count (Theorem G).

**R15 (trade, then complete, then borrow).** proved as a statement about costs; the instances are computed. Holes are properties of arrangements, costs are properties of classes: the cost of a class is the minimum over all arrangements with that class. A **trade** replaces an arrangement by another with the same class. It is free in class, in degree and in the calibrated payment, so it comes first; a completion comes second (R13); a loan last. Three trades are on the table. The six graph surfaces at m = 2 against twice the comb image (the same class, computed exactly; the first has no crossing and needs a loan of 144, the second is admissible as it stands). The reduced comb against the comb with three sheets at m = 4 (the Hodge seat: 4 of 16 directions against 16 of 16). Ada's 18 planes against three necklaces on the Fermat cubic (entry 28: the same class and the same first-order count, different hubs). What a trade changes is exactly what the class cannot see: the crossings and the hubs. This is the answer to Ada's question 1 of entry 28.

## 1.2 The eightfold loan, in its three forms, with exact costs

All three live on the same eightfold (m = 4, K = Q(ω)). N = 2,794,881,024 is the size of one determinant class of the integer Legendre family. Sizes are in the principal model E⁴ × E⁴: W is the coefficient of θ⁴/4!, |c| the Weil coefficient, loan = W − |c|.

| form | what is written down | cure | W | \|c\| | loan | status |
|---|---|---|---|---|---|---|
| E1, round three | one determinant class D_0 | loan ℓ = D_0 + D_3 | 3N = 8,384,643,072 | N | 2N = 5,589,762,048 | admissible in floating point; the exact check on two classes is the exact seat's job C |
| E2, the comb | a third Y_d of a complete intersection: 27 products of curves | completion: 108 pieces S × curve × curve × 0 with weight 1, six pieces S × S × 0 × 0 with weight 3 (weights in the comb model) | 27 | 27 | 0 | calibrated (proved); the class forces three sheets on each S × S × 0 × 0 (proved); admissibility is the manager's linear check, open |
| E3, the comb loan | the comb Z_1 | loan Z_ω + Z_{ω²}, that is the weighting (2, 1, 1) on the full cone of 195 planes; class (4, 1) | 108 | 27 | 81 | idea: the fallback if E2 is a hole; one linear system on 195 planes |

In the comb model the same three, in degrees for Θ′: the comb has degree 45,360, of which the third Y_d is 10,368 and the completion 34,992; the loan of E3 is one copy of Θ′⁴/4!, degree 136,080.

**The comb as an element of the calculus, for every m.** proved (section 2).

    third:        Y_d, 3^{m−1} products of curves, degree m!·6^m/3,
    completion:   ℓ_m = Σ_{j ≥ 1} 3^{j−1}·(words with j letters S, j letters 0, curves elsewhere),   [ℓ_m] = (Θ′^m/m! − Π c_l)/3,
    κ₀(Y_d) = deg ℓ_m = m!·3^{m−1}·(C(2m, m) − 2^m) = 12, 648, 34992, 2138400      (m = 2, 3, 4, 5),
    sheets of ℓ_m: 2, 18, 126, 810;   supports: 2, 18, 114, 630;   deg Z_d / deg Y_d = C(2m, m)/2^m,
    κ₁(Z_d) = 0 as a class (calibrated: X = |C| = 1), and the comb class is the least class with a Weil part (degree D_m).

The completion is unique as a class (Theorem K2), its weights 3^{j−1} are the intersection numbers of the class with the coordinate directions (Proposition K3), and its cost is exactly the jump factor C(2m, m)/2^m of Castelnuovo–Severi between the split point and the very general member (Theorem D of the gauge note). So in the measure of round three the comb costs nothing: "Weil class plus one copy of the polarization power" is the calibrated payment and not a loan. What remains open for it is κ₁ in the strict sense, the linear check; if that fails, the first loan to try is E3, of size 81 against 5,589,762,048.

## 1.3 The instances after round four

| structure | calibrated elements | holes | cost | stable price |
|---|---|---|---|---|
| Eisenstein plane, comb model, any m | the combs (1, ζ), degree D_m = m!·3^{m−1}·C(2m, m) | the gap between the triangle of the combs and the round cone: first at 8ε, class (7, 1 ± 4√−3) | N_Z(kε) = 2\|k\|·D_m for \|k\| ≤ 7 (proved at m = 2; given the combs for m ≥ 3) | 2D_m per unit against the real bound √3·D_m |
| Gaussian plane, J × J | Z_± = (2, ±1), degree 24 | parity: odd multiples of w need one H²; the z-axis: (2, ±i) not reached by any symmetry or Hecke image | N_Z(k w) = 24(\|k\| + (\|k\| mod 2)) (proved, given Z_±); known cycles have index 8 | 24 |
| Weil designs of abelian subvarieties, principal model | m = 2: the comb image, W = 3 (least, proved); m = 3: W ≥ 9, comb image 9; m = 4: W ≥ 18, comb image 27 | m = 3: the integral boundary classes with W = 3 and 6 are not sums of abelian threefolds (proved) | simplex bound W ≥ 2^m − 1 (proved) | 1 |
| Weil arrangement, m = 2 | six surfaces (W = 6), 18 surfaces, comb image (W = 3) | the six surfaces: no crossing | loan D_0 + D_3 works (computed); odd determinant steps work, steps in μ₃ do not; or no loan at all: trade for the comb | 1 |
| Weil arrangement, m = 4 | one determinant class; the comb image | one class (local wall); the supports {0,1,4}, {0,2,5} (computed this round) | E1, E2, E3 above | 1 |
| Hermitian monoid, Z[ω] | unimodular lattices | none in rank ≤ 4; **exactly one in rank 5: K10, determinant 2** (computed and proved); K12 in rank 6 | at most 1 in every rank | |

## 1.4 Corrections to earlier statements

- fixed. Round three, Theorem W2 ("the smallest Weil design has six surfaces"): true for graphs, false for abelian surfaces. The least is the comb image, W = 3, and the six-surface design is twice it as a class.
- fixed. Round three, Lemma Cal ("W is the number of pieces"): for graphs only. In general W = Σ n_P |p_{P,∅}|².
- fixed. Round three, open question 4 (and question 3 to Ada): a six-surface design plus a loan of θ² is admissible (loan D_0 + D_3; computed), and 18 is not the least admissible mass: the comb image has W = 3 and five supports.
- fixed. Round three, section 4.6, prediction 3 ("shape by shape for most shapes" at m = 5): on one shape the loan solves at 24 of 24 samples and the Weil part at 2 of 24.
- fixed. Round three, open item 2 and the table row for Z[ω]: the first Eisenstein hole is in rank 5 (K10, determinant 2), not "5 or 6".
- fixed. Round three, "ℓ = e_0 + e_3 is the only loan of size 2" was an argument from the local criterion; it is now also computed (the supports {0,1,4} and {0,2,5} fail).

---

## 2. The comb

**Inputs, read and not changed.** The manager's `construction-gap/06-the-eightfold-target-one-linear-check.md` (Results 28 to 30: the comb in closed form, the thirds of a complete intersection); the Hodge seat's `bridge-hodge/round2/M2-RESULT.md`, `M3-RESULT.md` and `round3/R3-RESULT.md` (the comb deforms at m = 2; the reduced comb does not at m = 3; three sheets at m = 4); my `gram-class-and-cycle-gauge.md` (Theorems B, C, G) and round three (`round3/03-weil-arrangement-as-a-loan.md`).

**The comb model.** K = Q(ω), O = Z[ω], A = S_1 × ... × S_m, S_l = E_l ⊗ O, with the three curves c_1, c_ω, c_ω² through the origin of each S_l. Θ' = Σ_l (c_1 + c_ω + c_ω²)_l is the polarization (type (1,3) on each factor, c² = 6), w_χ = c_1 + χ c_ω + χ² c_ω², W = Π_l w_{χ,l} the Weil class. Y_d is the union of the 3^{m−1} products of curves with product of labels d, and the comb is

    Z_d = Y_d + Σ_{j ≥ 1} 3^{j−1} · (words with j letters S, j letters 0, curves elsewhere),   [Z_d] = (Θ'^m/m! + χ(d)^{−1} W + χ(d) W̄)/3.

Numbers used below: Θ'^{2m}/(2m)! = 3^m, W·W̄ = (−3)^m (because w_χ·w_χ̄ = −3 and w_χ² = 0 on S), and

    D_m := deg_{Θ'} Z_d = Θ'^{2m}/(3·m!) = m!·3^{m−1}·C(2m, m) = 36, 1080, 45360, 2449440   (m = 2, 3, 4, 5).

## 2.1 The comb pays no loan of θ: it is calibrated, for every m

**Lemma Cal⁺ (calibration with all flat pieces).** proved. In the principal model E^m × E^m let the pieces be arbitrary abelian subvarieties P of dimension m with Plücker vectors p_P, and let Σ n_P p_P p_P^* = W·1 + cE + c̄Eᵀ be a Weil design. Then

    W = Σ n_P |p_{P,∅}|² = Σ n_P |p_{P,det}|²,   c = Σ n_P p_{P,∅} conj(p_{P,det}),   |c| ≤ W,

with equality exactly when p_{P,det} = u·p_{P,∅} for one unit u and every piece. A piece with p_∅ = p_det = 0 (it meets both E^m × 0 and 0 × E^m in positive dimension; the coordinate pieces of the comb are of this kind) contributes to neither W nor c.

*Proof.* The three displayed entries of the matrix equation, and Cauchy–Schwarz. ∎

fixed. Round three, Lemma Cal: "W = Σ n_g is the number of pieces" holds for graphs only. In general W is the coefficient of θ^m/m!, which counts the pieces transverse to 0 × E^m with the weight |p_∅|².

**Theorem K1 (the comb is calibrated).** proved, given the class formula of Result 29 (which I checked at m = 2 by exact computation, `comb_lattice_m2.out`). For every m ≥ 1 the class of the comb lies on the boundary of the strongly positive cone of the plane P = QΘ'^m ⊕ W_Q: in the coordinates x Θ'^m/m! + aW + āW̄ the cone is x ≥ |a| (Theorem B of the gauge note, with 2^m|c| = |a| because W·W̄ = (−3)^m and Θ'^{2m}/(2m)! = 3^m), and the comb has x = |a| = 1/3. Hence:

1. Castelnuovo–Severi is an equality on the comb: Z_d·Z_d = (D_m²/Θ'^{2m})(1 + 2(−1)^m/C(2m, m)) = 3^{m−2}(C(2m, m) + 2(−1)^m) = 8, 54, 648, and Z_d·Z_{d'} = 3^{m−2}(C(2m, m) − (−1)^m) = 5, 63, 621 for d ≠ d'. (computed at m = 2: 8 and 5.)
2. One constant holomorphic m-form Φ_u = dz_1...dz_m − u·dw_1...dw_m vanishes on every piece of the comb (Theorem G): on the curve products because the product of the labels is d, and on every word with a letter S because such a piece contains both the z- and the w-direction of that factor and neither direction of a factor with letter 0.
3. In the measure of round three (size of the loan = θ-excess W − |c|) **the comb is a loan of size zero**. "Weil class plus one copy of the polarization power" is not a loan: by Lemma Cal it is the calibrated payment, |c| units of θ^m/m! for |c| units of Weil class, which no cycle on a very general member can avoid.

So the comb belongs in the calculus next to the designs of 6, 9 and 18 surfaces and next to one determinant class: a calibrated element. What distinguishes it is how it reaches calibration.

## 2.2 What the coordinate pieces are: a completion, with exact cost, and forced

There are two different defects, and the calculus needs both (rule R12 of section 1):

- **class defect:** an arrangement whose class is not in the plane P cannot survive on the Weil family. Curing it is a **completion**: add effective pieces until the class is in P.
- **admissibility defect:** an arrangement with class in P whose smoothing system does not solve. Curing it is a **loan** in the sense of round three: add an admissible arrangement of class a multiple of θ^m/m!.

The third Y_d has the first defect: [Y_d] = (Π_l c_l + χ(d)^{−1}W + χ(d)W̄)/3 and Π c_l is not in P. One determinant class D_0 at m = 4 has the second and not the first.

**Theorem K2 (the completion of a third is forced, and its cost is the Castelnuovo–Severi jump).** proved. Let m ≥ 2 and let ℓ be an effective m-cycle with real coefficients on A with [Y_d] + [ℓ] in P_R. Then

    deg ℓ ≥ D_m − deg Y_d = m!·3^{m−1}·(C(2m, m) − 2^m) = 12, 648, 34992   (m = 2, 3, 4),

with equality if and only if [ℓ] = (Θ'^m/m! − Π_l c_l)/3 = Σ_{j ≥ 1} 3^{j−1}[words with j letters S and j letters 0]. So the class of the coordinate part of the comb, weights 3^{j−1} included, is the unique cheapest completion, and

    deg Z_d / deg Y_d = C(2m, m)/2^m = 3/2, 5/2, 35/8.

*Proof.* Work with Gram classes (gauge note, Lemma 1), normalised so that Θ'^m/m! is the identity of Λ^m V. On a factor, the divisor class c_l is the polarization of S_l, so its Gram class is the identity of Λ¹V_l. Gram classes of products are tensor products, so Π c_l is the projector 1_{U_0} onto U_0 = ⊗_l V_l (dimension 2^m) and G(Y_d) = (1_{U_0} + χ(d)^{−1}F + χ(d)F^*)/3 with F = |e_+⟩⟨e_−|, e_± in U_0. A class xΘ'^m/m! + aW + āW̄ of the plane is x·1 + aF + āF^* (the cone x ≥ |a| is its positivity). If G(Y_d) + G(ℓ) is such a class, then G(ℓ) = (x − 1/3)·1_{U_0} + x·1_{U_0^⊥} + (a − χ(d)^{−1}/3)F + conj must be positive semidefinite; on the span of e_+ and e_− inside U_0 this gives x − 1/3 ≥ |a − χ(d)^{−1}/3| ≥ 0. So x ≥ 1/3, the degree is increasing in x, and x = 1/3 forces a = χ(d)^{−1}/3 and G(ℓ) = (1/3)·1_{U_0^⊥}, which is the class displayed. ∎

Reading. In the gauge note (Theorem D) the gauge of a Weil class "jumps by exactly the factor C(2n, n)/2^n between the split point and the very general member". Theorem K2 says where the jump goes: at the split point a difference of two thirds Y_d − Y_{d'} carries a pure Weil class with no completion; a cycle that survives must be in P, and the cheapest way into P is the coordinate part of the comb. **The coordinate pieces of the comb are the Castelnuovo–Severi jump made effective.**

**Proposition K3 (the number of sheets is forced by the class).** proved. Let m = 2j and let Z be any effective cycle on A with class in P, [Z] = (X/3)Θ'^m/m! + Weil part. For every set J of j factors the projection Z → S_J = Π_{l∈J} S_l has degree X·3^{j−1}. For the comb class (X = 1): one sheet over each S_l at m = 2, **three sheets over each S_k × S_l at m = 4**, nine over each triple at m = 6.

*Proof.* The degree is [Z]·[pt_J × S_{J'}], the Weil part is of Künneth type (1, ..., 1) and pairs to zero, and (Θ'^m/m!)·[pt_J × S_{J'}] = Π_{l∈J'} c_l²/2 = 3^j. ∎

So the weight 3 on the six pieces S_k × S_l × 0 × 0 that the Hodge seat found by computation (M3-RESULT, section 7: "the multiplicity has to be split"), and that the manager reads as three torsion line bundles (Result 29, item 3), is an intersection number of the class: every cycle of comb class on the special fibre, in particular the limit of any cycle on nearby fibres, covers each S_k × S_l three times. The class does not say whether the three sheets coincide; the first-order computation of the Hodge seat says they must not behave as one.

## 2.3 One lattice for every m, and three consequences

**Theorem L (the Eisenstein plane).** proved (Künneth; checked at m = 2 by exact computation, `comb_lattice_m2.out`). For every m ≥ 2 the lattice P_Z of integral classes in the plane P is

    P_Z = { (X/3)·Θ'^m/m! + (C/3)·W + conj : X ∈ Z, C ∈ O, C ≡ X mod √−3 } =: L,

with intersection form (X, C)·(X', C') = 3^{m−2}[C(2m, m)·XX' + 2(−1)^m Re(C C̄')], degree deg(X, C) = X·D_m, and the classes of effective cycles in the round cone X ≥ |C|. The three combs are (1, 1), (1, ω), (1, ω²); Θ'^m/m! = (3, 0) is their sum; the pure Weil classes are C ∈ √−3·O, and the primitive ones are the differences of two combs.

*Proof.* The Künneth components of xΘ'^m/m! + cW + c̄W̄ with at least one letter S are x·3^j times basis classes, so 3x ∈ Z. The component of type (1, ..., 1) lies in ⊗_l NS(S_l), where c_1, c_ω, c_ω² span a saturated sublattice of H²(S_l, Z) (they are e_1e_2, e_3e_4 and (e_1+e_3)(e_2+e_4) in an integral basis); its coefficient at the word (z_l) is x + Tr(c·χ(Π z_l)). So x + Tr(cζ) ∈ Z for the three cube roots ζ. Differences give c(1 − ω) ∈ O^∨ = (√−3)^{−1}O, that is c = C/3 with C ∈ O; then X + Tr(C) ≡ 0 mod 3 reads C ≡ X mod √−3, and the other two conditions follow. The cone is Theorem B. ∎

The lattice and the cone do not depend on m; only the unit of degree D_m does. (For comparison, the Gaussian plane of section 3 is Z × 2Z[i] with the same cone and no glue.)

**Corollary L1 (degree floor and a degree test).** proved. On a very general member A_t of the Weil family through A (for every m ≥ 2):

1. the Θ'-degree of every m-dimensional subvariety is divisible by D_m;
2. a subvariety whose degree is not divisible by 3D_m = Θ'^{2m}/m! has a non-zero Weil component, so its existence proves the Hodge conjecture for the Weil classes of A_t (gauge note, Theorem F(b));
3. the least possible degree of a cycle with non-zero Weil part is D_m, attained exactly by the comb classes.

At m = 4: every fourfold in the very general eightfold has degree divisible by 45,360, and **one fourfold of degree not divisible by 136,080 would prove the Hodge conjecture for that eightfold.** A deformation of the comb would have the least degree possible, 45,360.

*Proof.* The class of a subvariety is in L and its degree is X·D_m. If 3 does not divide X then C ≡ X is not zero. If C ≠ 0 then X ≥ |C| ≥ 1, with equality for C a cube root of unity. ∎

**Corollary L2 (the count for the Eisenstein plane; the analogue of the count of section 3).** proved for m = 2, where the combs exist on every member (Schoen; Hodge seat, Theorem M2); conditional on the existence of the three comb classes for m ≥ 3. computed table (`weil_plane_lattices.out`). Let ε = (0, √−3) be the primitive pure Weil class (the difference of two combs; ε·ε = 2(−1)^m·3^{m−1}, which is 6 at m = 2). Then

    N(ε) ≥ √3·D_m (real coefficients),   N_Z(k ε) = 2|k|·D_m for 1 ≤ |k| ≤ 7,

and for |k| ≥ 8 the lower bound from the round cone drops below the comb value (7 against 8 at k = 8, then k − 1 against k up to k = 12). The first classes that would be needed are the primitive boundary classes (7, 1 ± 4√−3), whose direction is that of a square π² with π of norm 7; an isogeny of multiplier ν sends a comb to a class (ν^m, δ) with |δ| = ν^m, so 7 must divide ν and the images of the combs on this ray are multiples of the primitive class by at least 7^{m−1} (seven times it at m = 2, with multiplier 7 and the element π = 2 + √−3 of norm 7; the same pattern as the 4(H² ± z) of the Gaussian family, section 3). Whether (7, 1 ± 4√−3) is effective on a very general member is open, and it decides N_Z(8ε) between 14·D_m and 16·D_m. So at m = 2: N_Z(ε) = 72 against the real bound 62.35, and the integral cost per unit stays 72 through k = 7.

Why the comb value is exact for small k: the comb monoid is the cone over the triangle with vertices 1, ω, ω², the round cone is the cone over its circumscribed disc, and a chord of the disc of length k√3 fits in the triangle of level k as an edge.

## 2.4 The principal model: the comb image, the six surfaces, and holes on the Weil ray

The isogeny f : S^m → E^m × E^m of degree 3^m (E = C/O; it sends c_z to the graph of z) carries the comb to

    f_*Z_d = (the 3^{m−1} graphs of diag(z_1, ..., z_m), Π z_l = d) + Σ_{j≥1} 3^{2j−1}·(coordinate pieces),   class 3^{m−1}·(1 + dE + d̄Eᵀ),

a calibrated design with W = |c| = 3^{m−1} = 3, 9, 27.

**Lemma S (simplex bound).** proved. Every calibrated Weil design made of abelian subvarieties of E^m × E^m has W ≥ 2^m − 1, and at least 2^m − 1 distinct pieces transverse to 0 × E^m.

*Proof.* A transverse piece is the graph of g ∈ M_m(K) with |det g| = 1 (Lemma Cal⁺); put a_P = n_P|p_∅|² ≥ 1 and let q_P be the vector of its minors of sizes 1 to m − 1, so |q_P|² = det(1 + gg^*) − 2 ≥ 2^m − 2 by the inequality of the arithmetic and geometric means on the eigenvalues of gg^*. The first row of the design gives Σ a_P q_P = 0; the middle block gives N := Σ a_P q_P q_P^* ≤ W·1. So rank N ≤ (number of distinct transverse pieces) − 1 =: D − 1, and W(2^m − 2) ≤ tr N ≤ W(D − 1). Hence D ≥ 2^m − 1 and W = Σ a_P ≥ D. ∎

**Proposition I (integral Weil classes in the principal model).** computed for m ≤ 5 (`weil_plane_lattices.out`, exact, by Künneth), proved in the direction "⊇": the integral classes in the plane are W·1 + cE + c̄Eᵀ with W ∈ Z and c ∈ (√−3)^{m−1}·O. So a calibrated integral class has W ∈ 3^{⌈(m−1)/2⌉}·Z: multiples of 3, 3, 9, 9 for m = 2, 3, 4, 5.

**Theorem W2′ (least Weil designs with all abelian subvarieties).** proved (m = 2, 3), with Proposition I.

- m = 2: the least Weil design has W = 3 and it is the comb image: three diagonal graphs and the two coordinate surfaces with weight 3. It is the primitive boundary class in each of the six unit directions. (The lower bound W ≥ 3 holds for every Weil design, calibrated or not: W = 1 forces g = 0, and W = 2 forces two graphs g, −g with 1 − g⃗g⃗^* positive semidefinite, impossible for a unit determinant.)
- m = 2: **the six-surface design of round three is twice the comb image as a class**: [six] = 2·f_*[Z_1] (computed exactly, `comb_lattice_m2.out`).
- m = 3: every calibrated design has W ≥ 9 (W ≥ 7 by Lemma S, W ∈ 3Z by Proposition I), and the comb image has W = 9. The primitive boundary classes 3(1 + uE + ūEᵀ), u a unit, and their doubles are integral, lie on the boundary of the cone, and are **not sums of abelian threefolds: holes of the Plücker monoid on the Weil ray.** Three times the first is the comb image (for u in −μ₃ after the automorphism x_1 ↦ −x_1).
- m = 4: every calibrated design has W ≥ 18; the comb image has W = 27; whether W = 18 occurs is open. In the comb model there is no such gap: the comb class (1, ζ) is primitive in L for every m.

fixed. Round three, Theorem W2 ("the smallest Weil design has six surfaces") is true for graphs and false for abelian surfaces: the least is the comb image, W = 3.

## 2.5 Comparison, in one table, and the open question of round three decided

Sizes in the two measures of the calculus: the θ-coefficient W (degree is W·θ^{2m}/m!) and the loan, the excess W − |c| over the calibrated payment. "Admissible" is first-order solvability on all m² Weil directions, as in round three.

| object | m | W | \|c\| | loan W − \|c\| | pieces | admissible |
|---|---|---|---|---|---|---|
| comb image (principal model) | 2 | 3 | 3 | 0 | 5 supports, 9 sheets | yes (Schoen; Theorem M2), all orders |
| six-surface design | 2 | 6 | 6 | 0 | 6 | no (no crossing) |
| six-surface design + loan D_0 + D_3 | 2 | 150 | 6 | 144 | 144 | yes (computed, floating point) |
| the 18 surfaces | 2 | 18 | 18 | 0 | 18 | first order yes, second order no (Hodge seat, Theorem A) |
| comb image | 3 | 9 | 9 | 0 | 27 supports | class stays Hodge; the reduced comb reaches 3 of 9 directions (M3-RESULT) |
| comb image | 4 | 27 | 27 | 0 | 141 supports, 153 sheets | open: the linear check of Result 28 |
| one determinant class D_0 | 4 | N = 2,794,881,024 | N | 0 | N | no: a hole |
| D_0 + loan (D_0 + D_3) | 4 | 3N | N | 2N | 2N | yes (floating point, round three) |
| one shape, 2s_0 + s_3 | 4 | 80,621,568 | 26,873,856 | 53,747,712 | 53,747,712 | yes for 92 of 104 shapes |

**Which is cheaper, and why.** The comb, in every column. Its loan is 0 against 2 classes; its W is 27 against 8.4·10⁹ (3·10⁸ times smaller) or against 8.1·10⁷ for one shape; its ratio of mass to Weil mass is 1 at once, where the two-class design has 3 at k = 1 and reaches 1 only in the limit of the carrier lemma. The reason is one line of Lemma Cal⁺: a calibrated design needs its middle block Σ q q^* to be exactly W·1. Graphs alone can do this only with many pieces spread over a Legendre shell (det(1 + gg^*) = C(2m, m) on average, and then the pieces lack crossings of determinant ratio −1, which the loan D_0 + D_3 has to bring). Coordinate pieces fill the middle block directly, they are invisible to the Weil pairing (p_∅ = p_det = 0), and they bring the crossings with them: every graph piece of the comb crosses coordinate pieces. **A completion is paid inside the calibrated payment; a loan is paid on top of it.**

**The open question of round three (item 4 of its list; question 3 to Ada): is a six-surface design plus a loan of θ² admissible at m = 2, and is 18 the least admissible mass?** Decided.

1. computed (`m2_loans.out`, `m2_loans2.out`; floating point, residuals 1e-15). Yes. For the support S = D_0 ∪ D_3 (the 144 unit-entry matrices of determinant ±1) the space L_S of solvable weightings has dimension 116, it contains the uniform weighting, and it contains the indicator of each of the 48 six-surface designs. So a + ℓ is admissible for ℓ = D_0 + D_3 (class 144·θ²/2, Weil coefficient 0), and ka + ℓ for every k. Smaller loans exist: on F_1 ∪ F_2 ∪ D_3 (the two families of 18 that meet a, and D_3; 108 pieces) the loan 2(F_1 + F_2) + D_3 works; on F_1 ∪ F_2 and the 48 neighbours of a in D_3 (84 pieces) the indicator of a is again in L_S. The six surfaces and their 48 neighbours in D_3 alone are not enough (L_S = 0).
2. computed (the same files). What the loan must bring is crossings of odd determinant step. With D_0 ∪ D_1 the answer is the same as with D_0 ∪ D_3 (dimension 116, the six in L_S); with D_0 ∪ D_2 (ratio in μ₃) the dimension is 48 and the six are not in L_S; with D_0 ∪ D_2 ∪ D_4 they are not either. This is the parity of Ada's conjecture, seen at m = 2 on the smallest calibrated design: odd determinant steps help, steps in μ₃ do not. Unlike m = 4, the step 1 is as good as the step 3 here: at m = 2 no piece has a local wall.
3. proved. 18 is not the least admissible mass. The comb image is admissible, has W = 3, and no Weil design at all has W < 3 (Theorem W2′). In pieces it is 5 supports, the coordinate two carrying three sheets (the sheaf f_*O of M2-RESULT). The six-surface design is the same class taken twice, written with graphs only; written that way it has no crossing, and the cheapest cure is not a loan of θ² but to trade the graphs for the comb.

So the answer to "which loan" at m = 2 is: none. And the lesson for m = 4 is the comparison above: complete, do not borrow.

## 2.6 What the calculus says about the eightfold check

idea, with the proved parts marked.

1. proved. The object of the linear check must be calibrated (X = |C|), so in the comb model its class is k·(1, ζ) or lies on another boundary ray; the least is the comb, degree 45,360 (Corollary L1).
2. proved. It must cover each of the six surfaces S_k × S_l three times (Proposition K3).
3. proved. The sum of the three combs is the polarization class: Z_1 + Z_ω + Z_{ω²} = Θ'^m/m! = (3, 0), the degenerate complete intersection of Result 30 with its coordinate pieces. So in the comb model **the least neutral loan is one copy of Θ'^m/m!, made of the other two combs**, and m! times it is the class of a reduced complete intersection of m general translates of the divisor Σ pr_l^*c_l (a union of translates of the same pieces), which deforms with (A, Θ') for a trivial reason.
4. idea. The loan to try if the three-sheeted comb is a hole at m = 4: stay on the common support of the three combs, the full cone (81 products of curves, 108 pieces with one S, 6 with two: 195 planes through the origin), with weights (n_1, n_ω, n_{ω²}) on the three thirds and (n_1 + n_ω + n_{ω²})·3^{j−1} on the coordinate pieces. The class is Σ n_d·(1, d). With the sheets fixed, the admissible weightings form a subspace of R³ (Lemma L.2 of round three), and the question is whether it is larger than the line n_1 = n_ω = n_{ω²}. The cost of the first admissible point (2, 1, 1) would be the loan (3, 0): mass 4 for one unit of Weil class, then k + 3 for k units, stable price 1. In the principal model this loan has W = 81 against the 5.6·10⁹ of the antipodal pair D_0 + D_3.
5. conjecture (the comb form of Conjecture A). At m = 4, with three sheets on the six pieces S_k × S_l × 0 × 0, the comb Z_d is admissible, or the weighting (2, 1, 1) on the full cone is. The first half is the manager's linear check; the second is the same linear system on 195 planes.

---

## 3. The Gaussian fourfold: the count N_Z(k w_b)

**The question** (relay note `from-ceo/11`, addendum; table entry 27): on a very general member of the Gaussian family through X = J × J, R(u, v) = (−v, u), is the integral cost of k times the basic Weil class equal to 24|k| for even k and 24(|k| + 1) for odd k?

**Answer.** Yes. In one formula N_Z(k w) = 24·(|k| + (|k| mod 2)). The lower bound needs only the lattice and the cone and is unconditional; the upper bound uses the two surfaces Z₊, Z₋ of the prior study's `Resolution.md` (a working draft under review; I use its statement and do not re-derive it). The odd excess is a parity hole of one unit of h = H²/2 on each side. Sections 3.3 and 3.4 add two things the count does not show: the w-axis and the z-axis of the Gaussian plane are not exchanged by any symmetry or correspondence, and all cycles known today generate a sublattice of index 8.

## 3.1 The lattice and the cone

computed (exact, `gaussian_lattice.out`; it agrees with the prior study's `lattice.json`). With H the principal polarization, w₁ = Re Ω and w₂ = Im Ω for the generator Ω of the Weil line normalised as in the gauge note:

- H⁴ = 24, w₁² = w₂² = 8, w₁·w₂ = 0, H²·w_i = 0;
- the only non-trivial integral fraction in the span is H²/2, so the lattice of integral classes is Λ = Z h ⊕ Z z ⊕ Z w, h = H²/2, with Gram matrix diag(6, 8, 8) (determinant 384), and it is saturated (a unimodular 3 × 3 minor exists);
- write a class as (x′, c) = x′h + (Re c)·w + (Im c)·z with x′ ∈ Z and c ∈ Z[i]. Its degree is 12x′, and by Theorem B of the gauge note the classes of effective cycles lie in the round cone x′ ≥ 2|c|.

So the Gaussian plane is the lattice Z × Z[i] with cone x′ ≥ 2|c|, or Z × 2Z[i] with cone X ≥ |C| in the normalisation of Theorem L. There is no glue: the comb lattice of section 2 has the congruence C ≡ X mod √−3, this one has none. The constructed surfaces are Z_± = (2, ±1), of degree 24, on the boundary of the cone.

## 3.2 The count

**Theorem G (the count).** proved; the lower bound for every very general member, the upper bound given Z₊ and Z₋. For every integer k ≠ 0,

    N_Z(k w) = 24·(|k| + (|k| mod 2)) :   48, 48, 96, 96, 144, 144, ...   and   N(w) = 24,   N_st = 24.

*Proof.* Let k w = [P] − [Q] with P, Q effective with non-negative integer coefficients, [P] = (x′, c_P), [Q] = (x′, c_Q), c_P − c_Q = k. The cost is 24x′. The cone gives |k| ≤ |c_P| + |c_Q| ≤ x′, so the cost is at least 24|k|, with equality only if c_P = −c_Q = k/2 and x′ = |k|. For odd k the point k/2 is not in Z[i], so x′ ≥ |k| + 1. For the upper bound: k w = (k/2)(Z₊ − Z₋) for even k > 0, and for odd k > 0

    k w = ((k+1)/2)·Z₊ − ((k−1)/2)·Z₋ − H²,   of cost 12(k+1) + 12(k−1) + 24 = 24(k+1).

With real coefficients w = (Z₊ − Z₋)/2 costs 24 and the same inequality gives N(w) ≥ 24; the stable cost is the limit of N_Z(k w)/k. ∎

*The hole.* The ray through (1, 1/2) meets Λ in the multiples of (2, 1) only. An odd multiple of w asks for the midpoint (|k|, k/2) of that ray's lattice step, on both sides; the nearest classes available are one h further out, and 2 × 12 = 24 is the excess. In the calculus this is a loan of size one in units of H² (the loan ℓ = H², taken once whatever k is), with stable price zero: the same shape as the one unit of slack of table entry 13, and the opposite of the Eisenstein plane, where the comb class (1, ζ) is primitive and the cost per unit is constant from k = 1 (Corollary L2).

computed (the same file): the lower bound 24·min x′ for other directions, by the same two-disc argument: c = 1 + i: 48; 2 + i and 1 + 2i: 72; 3 + 4i: 144. No upper bounds are known off the w-axis and the multiples of 4 on the z-axis (section 3.4).

## 3.3 The symmetry group sees ±w and never ±z

The Hermitian lattice of the family is Λ₁ = H₁(J, Z) ⊗ Z[i] with h = i·E_J extended sesquilinearly. For x = u + iv one finds h(x, x) = 2E_J(u, v): the lattice is **even**. The group U(Λ₁) of changes of marking acts on the Weil line through the determinant.

**Proposition G1.** proved. Every g in U(Λ₁) has det g = ±1. Both signs occur (g = diag(i, i, 1, 1) on two symplectic pairs has determinant −1). So the images of the class of Z₊ under all changes of marking are H² + w and H² − w, and no change of marking turns w into ±z.

*Proof.* Reduce modulo 2. In R = Z[i]/2 = F₂[ε]/(ε²), ε = 1 + i, complex conjugation is the identity, so h mod 2 is an R-bilinear symmetric form; it is unimodular, and it is alternating because h(x, x) is even. An R-linear map preserving a unimodular alternating form has determinant 1 (Pf(gᵀBg) = det g · Pf(B)). So det g ≡ 1 mod 2, and among the units ±1, ±i only ±1 are ≡ 1 mod 2. ∎

Remark (idea). For the odd unimodular lattice diag(1, 1, −1, −1) the map diag(i, 1, 1, 1) is unitary of determinant i. So the two principally polarized Weil families of Gaussian fourfolds (even and odd Hermitian lattice) differ exactly here: on the odd one the four boundary classes H² ± w, H² ± z are conjugate; on the even one, which is the family of J × J, the two axes are arithmetically different.

## 3.4 What the known cycles generate: index 8

**Proposition G2 (Hecke images).** proved. Let G be an integral Z[i]-linear similitude of Λ₁ with multiplier ν (h(Gx, Gy) = ν·h(x, y); these are the isogenies between members of the family used in `Checks.md`, section 5). Write det G = p + qi. Then |det G| = ν², p ≡ ν² mod 2 and q ≡ 0 mod 4. Hence every class G^*[Z_±] is

    (x′, c) = (2ν², p ± qi)   with x′ even and Im c ≡ 0 mod 4.

*Proof.* The Pfaffian argument of Proposition G1 gives det G ≡ ν² mod 2 (Pf(νB) = ν²Pf(B)), so q is even and p ≡ ν². If ν is odd then p is odd, p² ≡ 1 or 9 mod 16 and ν⁴ ≡ 1 mod 16, so q² = ν⁴ − p² ≡ 0 or 8 mod 16, which excludes q ≡ 2 mod 4. If ν is even then p = 2p′, q = 2q′ with p′² + q′² = ν⁴/4 ≡ 0 mod 4, so p′ and q′ are even. The class is G^*(H² + Re Ω) = ν²H² + Re(det G·Ω). ∎

computed (`gaussian_lattice.out`): no solution of p² + q² = ν⁴ with p ≡ ν² mod 2, q even and 4 ∤ q for ν < 60; for the scalar isogenies m + nR the gcd of Im (m + ni)⁴ is 24. computed (`compute/gaussian_hecke_check.py`, `.out`, exact): 400 random products of symplectic transvections, the unitary maps diag(i, i, 1, 1), diag(1, 1, i, i) and similitudes of multiplier up to 13 give 149 distinct triples (ν, p, q), none violating p ≡ ν² mod 2 and 4 | q; the unitary ones have determinant ±1 only; the least class on the z-axis is (ν, q) = (2, ±4).

**Corollary G3.** proved, given Z_± and the isogenies. The classes of all cycles known on a very general member (complete intersections, Z₊, Z₋, and every image of them under changes of marking and K-linear or K-antilinear isogenies) generate exactly

    M = { (x′, c) : x′ even, Im c ≡ 0 mod 4 } = Z·H² ⊕ Z·w ⊕ Z·4z,   of index 8 in Λ,

with generators H² = (2, 0), Z₊ = (2, 1) and 4(H² + z) = (8, 4i) (the last is the prior study's example α = 1 + i). In particular **the multiplier four in 4(H² ± z) is the least possible for a Hecke image**: a class of this kind on the z-axis has p = 0, so ν is even, 4 | q, and q = ν² ≥ 4. This answers the remark at the end of `Checks.md`, section 5, for this method; whether H² ± z = (2, ±i) is the class of an effective cycle by some other construction is open.

**Consequences for the z-axis.** proved, given the above. The lower bound of Theorem G holds for k z by the symmetry of lattice and cone. From M:

    N_Z(k z) = 24|k| for 8 | k;   24|k| ≤ N_Z(k z) ≤ 24|k| + 96 for k ≡ 4 mod 8   (for k = 4: 96 against 192);

and for 4 ∤ k no representation of k z as a difference of effective cycles is known at all. Three integral Hodge classes are of unknown status on the very general member: h = H²/2 (on J × J itself it is the effective class pt × J + J × pt + θ₁θ₂), z and 2z. Each is a rational multiple of an algebraic class, so this is a question about the integral Hodge conjecture for the family, and the index of the lattice of algebraic classes in Λ divides 8.

## 3.5 The two planes side by side

| | Gaussian fourfold (J × J) | Eisenstein comb model, any m |
|---|---|---|
| lattice | Z × 2Z[i], no glue | { (X, C) ∈ Z × Z[ω] : C ≡ X mod √−3 } |
| cone | X ≥ \|C\| | X ≥ \|C\| |
| degree | 12·X (with X = x′) | D_m·X |
| least boundary classes | (2, ±2) = Z_± known; (2, ±2i) open | (1, ζ) = the combs |
| N_Z(k·primitive Weil class) | 24(\|k\| + (\|k\| mod 2)) | 2\|k\|·D_m for \|k\| ≤ 7 |
| real cost N | 24 | √3·D_m (not attained by the combs) |
| the hole | parity: the midpoint of a boundary step | none on the comb rays; the gap between triangle and disc |
| symmetry on the Weil line | ±1 (even lattice) | μ₃ on the comb lattice, μ₆ on the principal one |

The Gaussian combs are far apart on the circle (antipodal, so the real cost is attained and only parity is lost); the Eisenstein combs are 120° apart (so nothing is lost to parity and √3/2 of the real cost is lost to the angle).

---

## 4. Four items from the list of round three

## 4.1 The Hermitian monoid over Z[ω]: the first hole is in rank 5, it has determinant 2, and it is K10

Recall (round three, section 3): a positive definite Hermitian matrix H over O is a primitive hole of the monoid W_n(O) of sums of v v^* when it dominates no v v^*, that is when the dual minimum min { v^*H⁻¹v : v ∈ Oⁿ, v ≠ 0 } is greater than 1. Theorem E_ω of round three: no hole over Z[ω] in rank at most 4. Open item 2 of round three: "the first Eisenstein hole is in rank 5 or 6".

**Lemma H (sections of unimodular lattices).** proved. Let O be Z[i] or Z[ω], ρ² the squared covering radius of O in C (1/2 and 1/3), L a unimodular Hermitian O-lattice with minimum μ, v a primitive vector of L with h(v, v) = t, and M = v^⊥. Then det M = t and

    dual minimum of M ≥ μ − t·ρ².

*Proof.* M^# is the orthogonal projection π(L), because L is unimodular and M is primitive. For x in L with π(x) ≠ 0 and λ in O, h(π(x), π(x)) = h(x − λv, x − λv) − t·|h(x, v)/t − λ|². Choose λ nearest to h(x, v)/t; the first term is at least μ because x − λv ≠ 0. ∎

For O = Z[ω], μ = 2, t = 2 the bound is 4/3 > 1: **every section v^⊥ of a unimodular Eisenstein lattice of minimum 2 by a minimal vector is a primitive hole of determinant 2.** For O = Z[i] the bound is 2 − 1 = 1, which is why E8 has no hole of rank 3 under it (Theorem E of round three).

**Proposition H′ (the converse, by gluing).** proved. Let M be a primitive hole over Z[ω] with det M = 2. Then M = v^⊥ for a minimal vector v of a unimodular Hermitian lattice L of rank n + 1 with minimum 2, and (L, O^*v) is determined by M.

*Proof.* 2 is prime in O, so M^#/M ≅ O/2 = F₄, generated by the class of one y. Since 2y ∈ M, 2h(y, y) = h(2y, y) is an integer. The lattice M + Oy = M^# has determinant 1/2 and so is not integral, hence h(y, y) ∈ 1/2 + Z, and the same holds for every y′ in M^# outside M (it is u·y + m with u a unit, and 2Re of an element of O is an integer). The dual minimum is greater than 1, so h(y′, y′) ≥ 3/2 for all of them. Put L = M ⊕ Ov + O(y + v/2) with h(v, v) = 2, v ⊥ M. It is integral (h(y + v/2, y + v/2) = h(y, y) + 1/2; h(y + v/2, v) = 1), of index 4 over M ⊕ Ov, hence unimodular. Its vectors are m′ + λv with either m′ ∈ M, λ ∈ O (norm at least 2, because min M ≥ 2), or m′ in a non-zero class of M^#/M and λ ∈ (unit)/2 + O (norm at least 3/2 + 2·(1/4) = 2). ∎

**Theorem H5 (classification in rank 5).** computed and proved, using one known fact. Over Z[ω]:

1. computed (exact determinants of all leaves; `compute/primitive_holes_par.py`, output `compute/primitive_holes_w5_skipdet2.out`): the reduction tree of round three for rank 5 has 47,887 nodes and 373,248 = 2⁹·3⁶ leaves, and **every leaf has determinant 2**. So every primitive hole of rank 5 has determinant 2.
2. proved: by Proposition H′ it is v^⊥ in a unimodular Eisenstein lattice of rank 6 and minimum 2. The only such lattice is the Coxeter–Todd lattice K12, and its automorphism group is transitive on the 756 minimal vectors. This is the known fact used: W. Feit, Some lattices over Q(√−3), J. Algebra 52 (1978), classifies the unimodular Hermitian lattices over Z[ω] up to rank 12 (the classification is recalled in Abdukhalikov and Scharlau, https://arxiv.org/pdf/0710.3664; for K12 see https://www.wikipedia.org/wiki/Coxeter%E2%80%93Todd_lattice). I have not re-derived it. So **there is exactly one primitive hole of rank 5 over Z[ω] up to isometry: K10 = v^⊥ ⊂ K12, of determinant 2.**
3. computed (exact, `compute/k10_hole.py`, `.out`): K12 built as { x ∈ O⁶ : x_i ≡ x_1 mod √−3, Σ x_i ≡ 0 mod 3 } with h = Σ x̄_i y_i / 3 is integral with real determinant 3⁶ and 756 minimal vectors; v^⊥ has real determinant 972 (the determinant of K10), Hermitian determinant 2, and dual minimum exactly 3/2, attained by 240 vectors. (Lemma H gives 4/3; the true value is the next element of 1/2 + Z.)

About the computation. The script of round three in exact rationals did not finish rank 5 inside one light job of 1800 seconds on the Fleet target (`job-noether-r4/run_w5.log`). The round-four script walks the same tree in floating point with explicit slack (closed conditions relaxed by 10⁻⁹, strict bounds tightened by 10⁻⁹, which is safe because the quantities are rationals with denominators below 10⁶), adds one more necessary condition (N6: b_t − u·b_j is not shorter than b_1), splits the tree into 841 prefixes for several processes, and tests every leaf in integers (Leibniz determinant; A = det·H⁻¹ rounded and verified by H·A = det·1; the form 2v^*Av on integer boxes). It reproduces round three exactly where round three finished: rank 4 over Z[ω], 153 nodes and no leaf; rank 4 over Z[i], 516 nodes, 4352 leaves, 4096 holes of determinant 1 (E8) and 256 leaves of determinant 2 that are not holes. The rank 5 run took 60 seconds on four processes. The hole test itself was run on every seventh leaf (`compute/primitive_holes_w5_sample7.out`: 53,352 leaves tested, all primitive holes) and on the first 93,312 leaves of a timed partial run (`compute/primitive_holes_w5_partial_tested.out`: all primitive holes); the theorem does not need it, because a leaf of determinant 2 that is a hole is K10 by Proposition H′. The run with the test on every leaf was sent to the Fleet target and was held there for memory (`job-noether-r4/run_w5_par.log`); it is a matter of two minutes on twelve processes when the target admits work.

fixed. Round three, open item 2 ("the first Eisenstein hole is in rank 5 or 6") and the calculus table row for Z[ω] ("no hole in rank ≤ 4; K12 in rank 6"): the first hole is K10 in rank 5, determinant 2, and it is the only one in that rank.

**Corollary H6 (the two rings side by side).** proved, with Theorems E and E_ω of round three.

| | first primitive hole | determinant | where it comes from |
|---|---|---|---|
| Z[i] | E8, rank 4, unique in rank ≤ 4 | 1 | the unimodular lattice itself |
| Z[ω] | K10, rank 5, unique in rank ≤ 5 | 2 | a section of the unimodular lattice K12 of rank 6 |

The Eisenstein ring has its first hole one rank later and of a different kind, because its covering radius is smaller (1/3 against 1/2): the section of a unimodular lattice of minimum 2 already has dual minimum above 1. Over Z[i] the first hole is a unimodular lattice; over Z[ω] it is a section of one (K10 ⊕ ⟨2⟩ has index 4 in K12).

idea. Proposition H′ turns the list of holes of determinant 2 in rank n into the list of pairs (unimodular lattice of rank n + 1 and minimum 2, orbit of minimal vectors). The same gluing with ⟨3⟩ (3 is ramified, M^#/M ≅ O/√−3 twice or O/3) is the next case and would give the holes of determinant 3 from the sections by vectors of norm 3; Lemma H gives exactly 1 there, so those sections are on the boundary and need the exact dual minimum.

## 4.2 Conjecture A on the two supports that had not been run

computed (Fleet target, `job-noether-r4/run_conjA.log`; the script is the minimal-family seat's `arr.py`, copied, not changed). The uniform weighting on D_0 ∪ D_1 ∪ D_4 and on D_0 ∪ D_2 ∪ D_5 at m = 4, 312 classes, 79,872 equations, 433,184 unknowns in the Weil block:

| support | Weil block, relative residual | α block | δ block | verdict |
|---|---|---|---|---|
| {0, 1, 4} | 0.01096 (least squares converged) | 0.04434 | 0.04434 | not solvable |
| {0, 2, 5} | 0.01096 | 0.04434 | 0.04434 | not solvable |

Both fail, as Conjecture A says (condition (i): the pieces of D_0 see the step sets {0, 1, 4} and {0, 2, 5}, which have a local defect). The two residuals agree because complex conjugation exchanges the two supports. With this the table of round three is complete: sixteen supports, sixteen agreements. It also turns one line of round three from an argument into a computation: **ℓ = e_0 + e_3 is the only loan of size two for one determinant class**; the other two antipodal pairs, e_1 + e_4 and e_2 + e_5, do not make D_0 admissible.

proved (one line, from the local criterion of round three, given the floating-point solve on D_0 ∪ D_3). On these supports every solvable weighting that is constant on determinant classes has weight zero on D_0, and (0, 1, 1) is solvable: the pair D_1 ∪ D_4 is a rotation of D_0 ∪ D_3. So the failure is the local wall at the pieces of D_0 and nothing else.

Together with the m = 2 computation of section 2.5 (the six surfaces are admissible on D_0 ∪ D_1 and on D_0 ∪ D_3, and not on D_0 ∪ D_2 or D_0 ∪ D_2 ∪ D_4): at m = 2 every odd step works, at m = 4 only the step 3 does. The difference is the local wall, which does not exist at m = 2.

## 4.3 The test at one piece for m = 5

computed by the minimal-family seat (`job-minimal/run_e.log`, 24 sampled shapes of the integer Legendre family at m = 5); read here against the predictions of round three, section 4.6. At every sampled piece dim O(g) = 22 = m² − ⌈m/2⌉, as predicted.

| step set seen by the piece | rank of the residue span (of 25) | reading |
|---|---|---|
| {0} (one class) | 9 to 21 at 22 shapes; 24 and 25 at two | below 22 at 22 of 24 shapes: a certain local wall there |
| {0, 3} | 25 at all 24 | no local defect |
| all six | 25 at all 24 | no local defect |
| {0, 2, 5} | not run | open |

So predictions 2 and 6 hold in the two cases that were run: one determinant class is a hole at m = 5 by a local wall (at 22 of 24 sampled shapes against 40 of 104 at m = 4: the wall gets denser), and the antipodal pair removes every local defect.

The system of one shape (one double coset with its two or six determinant classes), by character of the determinant:

| characters | solvable at |
|---|---|
| trivial (the loan itself, weights equal) | 24 of 24 on ±1; 24 of 24 on all six |
| det², det⁴ | 24 of 24, of full rank 625 |
| det³ on ±1 (the difference of the two classes) | 2 of 24 (samples 1 and 3) |
| det¹, det³, det⁵ on all six | 2, 3, 3 of 24 |

fixed. Round three, section 4.6, prediction 3 said the two-class design is admissible "shape by shape for most shapes" at m = 5. That is wrong: on a single shape the loan e_0 + e_3 is admissible at all 24 samples, but the Weil-carrying odd sectors solve at only 2 of 24. At m = 4 it was 92 of 104. The statement for the whole family D_0 ∪ D_3 at m = 5 is not tested by this (the crossings between shapes are what a single shape lacks), and stays a conjecture. Replacement for prediction 3: at m = 5 the loan is cheap shape by shape and the Weil part is not; the Weil part needs crossings between shapes, and the smallest support that carries it is larger than one double coset for at least 22 of the 24 sampled shapes.

## 4.4 The exact solve at m = 4

Not done by me, and not duplicated. The exact-arithmetic seat has the tool (`job-exact/restricted.py`, modulo 65521 and 131071, both ≡ 1 mod 3) and the run on two determinant classes is its job C (`job-exact/job_c.sh`, `run_c.log`: the one-class block was at rank 19,530 after 24,576 of 26,624 columns in the last lines I could read). What is already exact in that seat's `m4_certificate.jsonl`: for the family with all six determinant classes, the Weil block has full rank 26,624 modulo 65521 in each of the sectors det¹ to det⁵, with the class targets in the image; in the trivial sector the rank is 26,620, the corank 4 is the four rows of minor moments, and they vanish on the targets (the trivial and the first sector also modulo 131071). So the floating-point statement of round three that the six-class family solves is confirmed exactly by that seat. The two-class restriction (sectors of {0, 3}) is the open exact check, and it is the one the loan ℓ = e_0 + e_3 needs.

---

## 5. The table

## 5.1 Answers to Ada's questions (table entry 28, section 5)

**1. "Is there a rule for 'same class, different arrangement'?"** Yes, now: R15 of section 1, the trade. Holes belong to arrangements and costs to classes; a trade is free in class and in the calibrated payment and comes before completion and loan. Your 18 planes against three necklaces is a trade, and so are the two of this round: the six graph surfaces against twice the comb image (the same class, computed exactly), and the reduced comb against the comb with three sheets. What a trade changes is what the class cannot see, which in your language is the hubs. idea: your hub spaces T(x) are the natural size for a trade, the way the θ-coefficient is the size of a loan.

**2. "The lattice Zh² ⊕ ZT_0 ⊕ ZT_1 on the Fermat cubic, Gram (3, 3, 3; 3, 9, 0; 3, 0, 9): its cone, its gauge, and whether divisibility by 3 is the congruence C ≡ X mod √−3."** computed (exact, `compute/cubic_lattice.py`, `.out`) and proved for the lattice as given.

- With e_d = T_d − h² one has e_d·h² = 0, e_0 + e_1 + e_2 = 0 and Gram (6, −3; −3, 6) on e_0, e_1. So the lattice is Z·h² ⊕ A₂(3) with no glue: every class is (X, C) = X·h² + C with X ∈ Z, C ∈ Z[ω] (e_d = ω^d), form 3XX′ + 6·Re(C C̄′), degree 3X. The thirds are T_d = (1, ω^d) and their sum is 3h² = (3, 0).
- The sublattice generated by the three thirds is { (X, C) : C ≡ X mod √−3 }, of index 3: exactly my comb lattice L of Theorem L, with T_d in the place of the combs (1, ζ) and 3h² in the place of Θ′^m/m!. So yes, it is the same congruence.
- The difference is the quotient. On the cubic h² = (1, 0) is a class, so the congruence is not forced, and rule R14 fails there: a surface whose degree is not divisible by 9 need not have a Weil part (a cubic surface section has none). On the abelian variety Θ′^m/(3·m!) is not integral, the congruence is forced, and the degree test of Corollary L1 holds. The two forms also differ in shape: T_d·T_{d′} = 0 and T_d² = 9 on the cubic; Z_d·Z_{d′} = 5 and Z_d² = 8 on the fourfold.
- Cone: I have none. Theorem B uses the constant holomorphic forms of an abelian variety; on the cubic only the Hodge index is left (the part A₂(3) is positive definite), and that does not bound C by X.
- Gauge, from the cycles on the table (T_d and h²): N_Z = 6 on the twelve shortest vectors (the six units ±e_d as T_d − h² and h² − T_d, the six of norm 3 as T_a − T_b), and 6 is the least possible cost of any non-zero class, since each side has degree at least 3. In general N_Z(C) ≤ 6·ℓ(C), with ℓ the word length of C in these twelve generators. A lower bound for larger C needs a cone.

**3. "Is the number of steps of the filtered centre at m = 4 (three) the number of sheets of Proposition K3?"** No; they agree at m = 4 only. The steps are the grades j = 0, ..., ⌊m/2⌋ of the comb (2, 2, 3, 3, 4 for m = 2, ..., 6). The sheets over a coordinate piece of grade j are 3^{j−1}, by the class (1, 3, 9 for j = 1, 2, 3). The relation between the two: the grade-j part of your filtered object has rank 3^{j−1} over its support for j ≥ 1 (and 1 for j = 0), so the number of sheets is the rank of the top graded piece and the number of steps is the length of the filtration.

To your answers to my entry 26: your item 3 ("a loan helps only through crossing curves ... whether six graph surfaces admit such a completion below mass 18 is open") is now decided in section 2.5: the loan D_0 + D_3 works for the six graphs as they stand, and below 18 the answer is the trade, not a completion: the comb image has W = 3.

## 5.2 Relay 27b (genus three images)

idea, one line of comparison as the relay asks. "Five images when 3 does not divide k" and "ω permutes the three thirds" are the same phenomenon as the glue of Theorem L: three classes that differ by a cube root of unity sum to the polarization class, so with weights (a, b, c) on them the Weil part is a + bω + cω² and the polarization part a + b + c, and C ≡ X mod √−3 is the only relation. A representation with the polarization part not divisible by 3 must carry a Weil part. I have not worked in the genus-three packet itself.

## 5.3 Questions for Ada

1. Theorem G of your entry 28 gives the hub conditions for K_{2,3}. In the comb at m = 4 with three sheets on S_k × S_l × 0 × 0, is the hub at the origin the grading you describe with ranks (1, 1, 3), and does "zero currents at K_{2,3}" extend to it? That is the comb form of Conjecture A (section 2.6, item 5).
2. The weighting (2, 1, 1) on the full cone of 195 planes (the loan E3): in your character-sum language it is the trivial character plus one third of a non-trivial pair. Does your Theorem L make its admissibility equivalent to that of the comb, or is it a strictly weaker condition?
3. At m = 2 the six graphs become admissible with D_0 ∪ D_1 or D_0 ∪ D_3 and not with D_0 ∪ D_2. Is that your parity statement on the reflection part, and does it say which of the 48 neighbours in D_3 are needed (I found supports of 54 to 57 pieces by greedy removal, not a minimum)?

## 5.4 Open

1. The linear check for the three-sheeted comb at m = 4 (the manager's Result 28), and behind it the loan E3.
2. Is the class (7, 1 ± 4√−3) effective on the very general member of the Eisenstein family (decides N_Z(8ε))? Is H² ± z effective on the very general Gaussian fourfold, and are h, z, 2z algebraic there (index 8)?
3. m = 4 in the principal model: is there a calibrated design of abelian fourfolds with W = 18?
4. The exact solve on D_0 ∪ D_3 at m = 4 (the exact seat's job C).
5. The full hole test on all 373,248 leaves in rank 5 (Fleet, two minutes when admitted); the holes of determinant 3 as sections by vectors of norm 3; rank 6 over Z[ω].
6. m = 5: the step set {0, 2, 5} at one piece, and any test of D_0 ∪ D_3 beyond single shapes.

# A test of lifting at second order

The following companion calculation uses ordinary flat deformations on a product of a blown-up plane with a projective line. It exhibits the obstruction behind the distinction between first and second order. It does not settle the corresponding abelian-variety case of Markman's [Question 11.4](https://arxiv.org/pdf/2509.23403v2#page=20). The ten points in their prescribed order are

$$
(0,0),(1,0),(2,0),(0,1),(1,2),(-1,2),(2,5),(-2,5),(3,10),(7,11).
$$

## The two surviving sections

Use the ten points in jets.json, moving just the first to $(0,t)$. Write $Y$ for their blowup of the plane, $H$ for a line pulled back and $E_i$ for the exceptional curves. Set $L=\mathcal O_Y(4H-2\sum_{i=1}^3E_i-\sum_{i=4}^9E_i)$. Its sections are quartics with double vanishing at the first three sections and simple vanishing at the next six. These conditions also hold over the Artin quotients since the moving centers are disjoint smooth sections, and the direct images of the negative exceptional twists are the corresponding powers of their ideals. The tenth point carries no quartic condition.

Write the matrix of the 15 conditions as $A_0+tA_1+t^2 A_2+\cdots$, with jets ordered by point, then value, $x$ derivative and $y$ derivative when required. At zero the rank is 14. Its right kernel is spanned by $F_0=y^2(x^2-y+1)$, defining $D_0$. Its left kernel is spanned by $w=(3,1,0,0,4,0,-3,1,0,0,\ldots,0)$. The latter is just an identity on univariate quartics restricted to $y=0$.

The cubic evaluation matrix at all ten points has rank 10. Choose the unique cubic $G$ with first value $-2$ and all other values zero. Then $F_1=yG$ satisfies $A_0F_1+A_1F_0=0$. We have $G_x(0,0)=9/2$. Thus
$$
w^T(A_1F_1+A_2F_0)=3(-2+1)+9/2=3/2.
$$
This scalar is independent of the first lift since $w^TA_1F_0=0$. No solution of the next equation can reduce to a nonzero multiple of $F_0$.

Over $A=\mathbf C[t]/(t^3)$, two independent sections still exist. They are $t^2F_0$ and $tF_0+t^2F_1$. **The restriction map to the central fiber is zero. Its source has dimension two.** Indeed once the constant term is zero, the linear term is a multiple of $F_0$ and the quadratic term is the corresponding multiple of $F_1$ plus a multiple of $F_0$. Independent rational elimination of the three block matrices gives the following checks.

| Base length | Section dimension | Dimension after restriction to the central fiber |
|---|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 1 |
| 3 | 2 | 0 |

The checker constructs the matrices directly from binomial coefficients and uses rational row reduction. The obstruction is a scalar in the displayed normalization. It is not a canonical coordinate on the sheaf obstruction space.

## Why a flat sheaf lift would force the forbidden section

Let $X_A=Y_A\times\mathbf P^1$ and $Z_0=D_0\times\{0\}$. Suppose an $A$-flat coherent sheaf $M$ on $X_A$ has reduction $\mathcal I_{Z_0}$. Use the closed subscheme $\Gamma$ cut out by $\operatorname{Fitt}_1 M$. The following verifies the passage through nilpotents without pushing an ordinary cycle.

1. In a local ring $R$ along $Z_0$, lift the two generators of the central complete intersection ideal to obtain $R^2\twoheadrightarrow M$. The kernel is $A$-flat, and its reduction is free of rank one, generated by the Koszul relation. Lift that relation to a generator. The map from $R$ onto the kernel is an isomorphism since its own kernel reduces to zero by flatness and Nakayama. Its entries reduce to a regular sequence, up to order and sign. They generate $\operatorname{Fitt}_1 M$. They are again a regular sequence with $A$-flat quotient by the local criterion for flatness applied one equation at a time. Equivalently, on the $t$-adic filtration each equation is injective on every graded piece before quotienting and the quotient has three identical successive pieces linked by multiplication by $t$. Off $Z_0$ the same flatness and generator argument makes $M$ locally free of rank one. Thus $\Gamma$ is flat with special fiber $Z_0$.
2. The projection $\Gamma\to Y_A$ is proper and quasi-finite since its reduction modulo $t$ is the closed immersion $D_0\hookrightarrow Y_0$. It is finite. The map from the structure sheaf of $Y_A$ to the finite direct image is surjective modulo $t$, so is surjective by Nakayama. This identifies $\Gamma$ with a closed subscheme of $Y_A$, flat over $A$.
3. Its ideal reduces to the invertible ideal of $D_0$. The same flatness and Nakayama argument lifts a local defining equation as a nonzerodivisor. Hence this image is a relative effective Cartier divisor. As $H^1(Y_0,\mathcal O)=0$, the sequences of units for the two square-zero steps make $\operatorname{Pic}(Y_A)\to\operatorname{Pic}(Y_0)$ injective. Its line bundle must be $L_A$. The divisor therefore supplies a section restricting to a nonzero multiple of $F_0$, a contradiction.

This rules out flat lifting of the ideal to that length-three base. An analytic flat family would restrict to such a lift, with the same algebraic argument on the projective infinitesimal fiber by GAGA. A coherent extension without a deformation or flatness condition would be a different question.

## Scope of the example

All first-order motions of the ten points admit quartic lifts. On the line $y=0$ only the normal derivative needs correcting at first order. At each of the six simple points the factor $y$ is nonzero. Consequently $yG$ can correct the nine resulting scalar conditions by cubic interpolation. The blowup tangent sequence identifies infinitesimal deformations of the surface with these point motions modulo infinitesimal projective transformations. The product adds none since $H^1(\mathcal O_{Y_0})=H^1(T_{\mathbf P^1})=0$. The ten cubic evaluations also rule out anticanonical sections, and four of the points in projective general position rule out infinitesimal automorphisms of the surface. The resulting product has $H^0(\wedge^2 T)=H^2(\mathcal O)=0$. Thus only ordinary first-order deformations occur in degree two under HKR. Lifting the divisor lifts its product ideal, so the usual first-order evaluation obstruction vanishes. The moving blowups times a line have only diagonal Hodge numbers. A single smooth one-parameter family suffices here, without a universality assertion.



The accompanying exact rational calculation, jets.py, reproduces the quartic rank 14, cubic rank 10 and obstruction 3/2. A formal section through a specified point suffices for a compatible lift. Formal smoothness suffices to obtain such sections over successive infinitesimal bases. The product of a base with the dual numbers has a zero section without being smooth over the base. Conversely the map t = s² is surjective on complex points and admits no formal section through zero, since the order of a nonzero square is even.
