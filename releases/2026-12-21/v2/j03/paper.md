> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-22.md#j03).

# Residue complexes and the next table

A residue that vanishes under the next differential is a cycle. Realization asks for a preimage under the preceding differential. For the chain of integers with maps multiplication by two followed by zero, every middle integer is a cycle and odd integers have no preimage. The precise obstruction is the middle homology class. Translate each proposed table into that class before using a vanishing assertion. We retain the two arguments with their original labels, Ada and Noether, and local numbering. This comparison is the proposed common statement. Any stronger identification in either part remains subject to review.

# I   ·   Ada

## The arrangement principle: residue complexes, their hidden homology, and three places where they close

 Each statement is tagged: proved, computed, conjecture, idea, fixed.

Proofs and tables for this half: `ada/round3/01-arrangement-principle.md` (sections 1 to 4 below), `ada/round3/02-two-new-instances.md` (section 5), `ada/round3/03-first-order-D3.md` (section 6). Scripts and outputs: `ada/round3/compute/`. Vocabulary of `JOINT-ada.md`, `JOINT2-ada.md` (loan structures; a *linearized* loan is a linear map δ : V → H with capacity δ(V)), of the manager's file 04 and of the prior study's grid notes.

## 0. What is new, in one page

1. **The principle.** A smoothing system is the middle of a three-term complex T_E → H_P → C (crossing parameters, obstructions of pieces, cohomology), and the only invariant of a family of pieces is its hidden homology 𝔥 = ker σ / im ∂. If 𝔥 = 0 the family smooths, for every weighting, exactly where its class stays Hodge. Section 1. proved
2. **The grid is exact.** The cofactor tests of the study's grid are the cohomological tests, one for each basis form of H^{m−1}(A₀, Ω^{m+1}); hence C(2m, m−1)², and both halves of the grid control are one statement. Section 2. proved
3. **The weights are sectors.** A torus-closed family is N arrangements, one for each character of the determinant: one carries cθ^m, two carry the Weil form and its conjugate, the rest carry 0. Positivity forces the θ-sector, and the cheapest positive integral weighting with a Weil part is (2, 1, …, 1): a loan of N. Section 3. proved, computed
4. **Crossings are reflections, and there is a second loan.** One orbit of the monomial group lends itself the smoothings of its reflection crossings. This loan is free in class, exact in the even sectors (computed to m = 6), and in the odd sectors its capacity is at most 4m − 2 lines per direction against m²: enough exactly for m ≤ 3. Section 4. proved, computed
5. **Why 1, 1, 6, and what m = 5, 6 need.** Six is the whole unit group and no dimension asks for more; what grows is the number of non-unitary crossings every piece must have: 2, 7, 14 for m = 4, 5, 6. The failure of one and three classes at m = 4 is hidden homology, not a shortage of unknowns. Section 4. proved, computed, conjecture
6. **Two other places.** Tate classes of Weil type at the superspecial point in characteristic 2, where the grid is the matrix ring M_m(F₄) and exactness is a finite exact computation; and planes in cubic fourfolds at the Fermat point, where the residue matrix is an incidence matrix, exactness is connectedness, and the loan is a coplanar triple of class h². Section 5. proved, computed
7. **The centre identity is true.** The flower Z₃(0) is an exact residue arrangement. With its origin removed it deforms to first order along all nine Weil directions of Jac(C)⊗O_K, for every non-hyperelliptic C of genus 3. The three sheets of the centre through the small diagonal must carry one and the same one-form, which is why round two found 3 relations and not 9. Section 6. proved

## 1. Residue arrangements

**Definition.** Pieces g ∈ P with obstruction spaces H_g; crossings e = {g, g′} with parameter spaces T_e and residue maps ρ_{e,g}, ρ_{e,g′}; directions 𝒟 with ob_g : 𝒟 → H_g; a cohomology space C with σ_g : H_g → C such that σ_gρ_{e,g} + σ_{g′}ρ_{e,g′} = 0 (residue theorem) and σ_g ob_g(κ) = κ⌟[g] (Bloch). Then

    T_E --∂--> H_P --σ--> C,   σ∂ = 0;      Sol_n = {κ : n·ob(κ) ∈ im ∂},   Hdg_n = {κ : σ(n·ob(κ)) = 0};
    Tests = ker ∂ᵀ ⊃ Tests_coh = σᵀ(C*);    𝔥 = ker σ / im ∂.

**Theorem A.** proved. Sol_n ⊂ Hdg_n with Hdg_n/Sol_n ↪ 𝔥; dim Tests − dim Tests_coh = dim 𝔥; if 𝔥 = 0 (*exact*) then Sol_n = Hdg_n for every weighting, of either sign; everything is linear in n; new crossings only shrink 𝔥.

In the loan calculus of round two: (T_E, H_P, ∂) is a linearized loan structure and Theorem A says what its capacity is measured against. A *loan* in an arrangement is a set of pieces with positive weight whose role is to carry crossings; its capacity is what it adds to im ∂ and its cost is what it adds to the class. In an exact arrangement capacity is no longer a question and a loan is admissible exactly when its class keeps the Hodge locus.

The injection in Theorem A is not a bijection: in characteristic 2 the family SL₂(F₄) and its 18 matrices without zero entry (the reduction of the E8 arrangement) have hidden homology and still solve every direction their class allows (section 5). computed

## 2. The Weil arrangement and the grid

Pieces Γ_g, H_g = M_m(C), crossings g′ − g = abᵀ with residue ±ab*, ob_g(φ, α, δ) = φ + δḡ − gα − gφᵀḡ, C = H^{m−1}(A₀, Ω^{m+1})*.

**Theorem B.** proved. The cofactor test F^{I,J,K,H}(g)_{ij} = p_{I∖i,J}(g)·conj p_{K,H∖j}(g) is σᵀ of the basis form dx_{J^c}dy_I ⊗ dx̄_{H^c}dȳ_K of H^{m−1}(Ω^{m+1}). With the Claim of `Grid.md`: the grid is exact for every m, and for every weighting of the grid Sol_n is the first-order Hodge locus of Σ n_g[Γ_g]. `Grid-control.md` is the two cases "class of θ-type" and "class with a Weil component".

**Corollary.** proved from Theorem A and the runs on record. The one-class Legendre family is exact at m = 3 (the study's rank certificate) and has hidden homology at m = 4, as does the three-class family; the six-class family behaves as exact on all 36 directions under both weightings tested.

## 3. Sectors and the price of positivity

**Theorem C.** proved. For a family closed under diagonal matrices over μ_N and weights χ_j(det g)·f(g): χ₀ has class Σ c_aθ_x^aθ_y^{m−a} (= cθ^m/m! on a Legendre shell); χ_{+1} has class a multiple of W = dy_{[m]}⊗dx̄_{[m]}, Hodge locus {δ = 0}; χ_{−1} a multiple of W̄, Hodge locus {α = 0}; all other characters have class 0.

computed (m = 2, one orbit of 864 pieces, rank 3416 of 3456): χ₀, χ₂, χ₃, χ₄ solve all 10 directions; χ₁ all but δ; χ₅ all but α; (2,1,1,1,1,1) exactly the Weil directions; all ones everything.

**Proposition C1.** proved. For weights n_k ≥ 0 on the N determinant classes, Σ n_k ≥ |Σ n_k z^k|, with equality only for one class. If all n_k are positive integers then Σ n_k − |Σ n_k z^k| ≥ N, with equality exactly for (1, …, 1) + c·(one class). So (2, 1, 1, 1, 1, 1) is the cheapest weighting of a full family with a Weil part, and its loan is one copy of the family, of class cθ^m: in Noether's terms a loan in the currency of complete intersections, at the fixed price N.

## 4. The reflection loan; why 1, 1, 6; predictions

**Lemma D.** proved. The rank-one neighbours of g are g·r and r·g, r a transvection or a pseudo-reflection; the determinant ratio of a crossing is det r. Inside one determinant class every crossing is a transvection.

**Lemma D1.** proved. For the monomial group W = G(N,1,m), the unitary-reflection crossings at g have residue lines g·ccᵀ and ccᵀ·ḡ, spanning g·Sym² + Sym²·ḡ: all of M_m for gg* with distinct eigenvalues, only g·Sym² for g unitary.

fixed (file 04, Result 8, consequence 2): "every R is supported where the piece's own matrix is" holds for diagonal pieces, not for monomial pieces with different permutations. The conclusion stands because ob_g ∈ g·∧² and the reflection residues lie in g·Sym².

**Theorem D2.** proved. On one orbit W g W with weights χ_j(det) and reflection crossings only, an equivariant solution satisfies t_e(φs̄) = (−1)^j t_e(φ) on every swap crossing. For j odd, t_e(φ) depends only on the two columns (rows) of φ the swap touches, and the residue sum at g for φ = E_ab lies in g·S_b + S_a·ḡ, of dimension at most 4m − 2. The reflection residue map has rank at most m²(4m − 2) in odd sectors.

computed (generic Legendre-shell orbit, N = 6 and 4): the bound is attained, rank min(m⁴, m²(4m − 2)) for m ≤ 6; even sectors are exact with reflections alone for m ≤ 6; in odd sectors the reflection-solvable Weil directions number 4, 9, 8, 10, 12 of 4, 9, 16, 25, 36 for m = 2, …, 6.

**Conjecture D3.** conjecture. Even sectors of a generic Legendre orbit are exact with reflection crossings alone, for every m.

**Two loans.** The class loan (Proposition C1) costs class and is forced by positivity. The reflection loan costs no class: the pieces of one orbit lend each other. It is the linearized loan of round two with capacity 4m − 2 against requirement m² in the sectors that carry the Weil class: deficit (m − 2)² − 2 = 0, 0, 2, 7, 14 for m = 2, …, 6.

**Why one class at m ≤ 3 and six at m = 4.**
- proved. A one-class family has no reflection crossing. A W-closed family has every class, because det W = μ_N; on the Legendre shell the classes are the N units, so six is the whole group for Q(ω) (four for Q(i)).
- computed. At m = 4 the unknowns outnumber the equations for one class (1.31 to 1; 17 to 74 crossings per piece, mean 39.6, against 16 and 32) and for three classes (4.08 to 1), and both fail; six classes with only non-unitary crossings (6.7 to 1) solve. The failures are hidden homology.
- computed (my runs on the manager's Γ-reduced families, weights (2,1,1,1,1,1)). m = 3: all crossings 4.5e-11; unitary only 0.014; unitary plus one non-unitary crossing per piece 5.2e-11. m = 4: unitary only 0.037; unitary plus a random 3% and 6% of the non-unitary orbits (some pieces with none) 0.0091 and 0.0035, not solved; unitary plus 15% (every piece at least 4) 1.1e-10; non-unitary only 2.5e-10. The sharp threshold run (every piece at exactly 2, 3, 4, 6, 10) was held by Fleet before dispatch and did not run.
- conjecture (parity). For m ≥ 4, a Legendre family whose crossings all have determinant ratio in μ₃ has hidden homology. What six classes add to three is exactly the odd-ratio crossings.
- idea. m ≤ 3 is the range where a piece's obstruction along a matrix unit is paid inside the 4m − 2 lines its row and column reach; from m = 4 two lines per direction are missing, they come only from crossings that change the determinant by a unit, and the unit group comes in whole.

**Predictions.** Classes: six (four for Q(i)) for every m ≥ 4, never more (proved as a count, conjecture as sufficiency). Weights: any positive weights constant on classes with Σ n_k z^k ≠ 0, cheapest (2,1,1,1,1,1) (proved given exactness). Supply (proved as a necessary condition): every piece of a W-closed family needs at least (m − 2)² − 2 non-unitary crossings and the mean must be at least twice that:

| m | Weil directions the reflections solve | non-unitary crossings, each piece | mean | mean with no reflection loan |
|---|---|---|---|---|
| 4 | 8 of 16 | 2 | 4 | 32 |
| 5 | 10 of 25 | 7 | 14 | 50 |
| 6 | 12 of 36 | 14 | 28 | 72 |

conjecture. At m = 5 the six-class Legendre family with (2,1,1,1,1,1) solves exactly the 25 Weil directions; one or three classes fail; six classes with unitary crossings only solve a 10-dimensional space.

## 5. Two other places

**I. Superspecial point, Tate classes of Weil type.** Pieces: graphs Γ_g on E^m × E^m, E supersingular with O_K ⊂ End(E); only g mod p matters. Crossing: rank one. Residue: a(b^σ)ᵀ. Obstruction: φ + δg^σ − gα − gφᵀg^σ, Frobenius in place of conjugation. proved (dictionary). For p = 2 the study's four-value alphabet is the set of Teichmüller lifts of F₄ and the grid is M_m(F₄). proved

computed, exact over F₄, m = 2: grid 256 pieces, 9600 crossings, rank 1008 of 1024, **16 tests = C(4,1)²: exact**; the 54 invertible matrices without zero entry: exact; SL₂(F₄) and its 18 matrices without zero entry (the reduction of the E8 arrangement): 34 and 28 tests. Weights modulo 2 satisfying the moment conditions (rank 36 over F₂) with Weil coefficient 1 or ω: 141 odd pieces, solvable directions **exactly the four Weil directions**; coefficient 0: all ten.

**II. Cubic fourfolds, the Fermat point.** Pieces: the 405 planes, H_P = H¹(N_P) of dimension one, ob_P(v) = v·[P]. Crossing: two planes sharing a line; T¹ = O_L(2); residue image (1, −1). The residue matrix is the incidence matrix of the crossing graph.

**Theorem II.1.** proved. A set of planes is exact if and only if it is connected through shared lines; then the residue system of any weighting is solvable exactly on the Hodge locus of its class. The loan is a coplanar triple, P + P′ + P″ = h², and h² plays θ^m.

computed: the crossing graph of the 405 planes is connected (4860 crossings, rank 404, one test): exact. 1620 coplanar triples. Two disjoint planes (discriminant 14): 18 of 20 directions; with one coplanar triple lent, five planes with the numbers of a quintic del Pezzo surface (degree 5, self-intersection 13, discriminant 14), connected: 19 of 20, the Hodge locus.

idea. Wherever pieces are rigid with one-dimensional H¹(N) (planes in cubic fourfolds, Lagrangian planes in hyperkähler fourfolds) exactness is connectedness. The abelian case is harder only because H_g = M_m(C); hidden homology is what connectedness becomes. A third reading, for Beilinson–Bloch cycles on a CM fibre, is in `02-two-new-instances.md` (idea; the modular direction is (0, 1, 1), ob_g = ḡ − g).

## 6. First-order D₃

C non-hyperelliptic of genus 3, f(p, q, r) = a(p)⊗1 + a(q)⊗ω + a(r)⊗ω², T = f(C³), petals B_i = J⊗α_i, Z the flower Z₃(0).

- **Proposition 1.** proved. f is an embedding off the small diagonal δ and contracts δ; Z∖0 has normal crossings along three surfaces and nothing else.
- **Proposition 2.** proved. (T, 0) is the contraction of δ: normal, tangent cone the cone over C_can × P¹ in the Segre cone, multiplicity 8, not Cohen–Macaulay. The petals are three rulings of the Segre cone.
- **Lemma 3.** proved with a proviso. If O_Z has depth ≥ 2 at 0, the flower deforms to first order if and only if Z∖0 does. In the cone model Z is Cohen–Macaulay at 0 if T ∩ (B₁ ∪ B₂ ∪ B₃) is reduced; computed in degrees ≤ 7: it is, with h-vector (1, 3, 3, 3, 1) and five generators (Pfaffian numerics; idea).
- **Theorem 5 (three sheets, one form).** proved. Sections s_{η₁}, s_{η₂}, s_{η₃} of T¹ on the three diagonals lift to a section of the reflexive normal sheaf N^ with simple poles near δ if and only if η₁ = η₂ = η₃ there. Admissible sections: V*, of dimension 3, inside (V*)³.
- **Theorem 7.** proved. H¹(C³, N^) = H¹(f*T_A)/H¹(T_{C³}), of dimension 36; the semiregularity map is injective on it (rank computed in round two).
- **Theorem 9 (centre identity).** proved. ob_T(κ_a) = δ_T(s_η, s_η, s_η) for η = η(a) the form forced by the petals. Proof: the difference is killed by σ (residue theorem, Bloch, Theorem 4 of round two) and σ is injective.
- **Corollary 10.** proved. Z∖0 deforms to first order along all nine Weil directions, with a unique T¹-section. With the proviso of Lemma 3, so does Z.
- proved. The flower is an exact residue arrangement: H_P = 9 + 9 + 9 + 36, rank σ = 60, admissible parameters V* mapping isomorphically onto ker σ.

The Hodge seat found at the comb point that a multiplicity-three locus must become three sheets glued to different partners. At the Jacobian point the three sheets are sheets of one piece, the partners are the three petals, and the rule is Theorem 5. It is the same rule as the weights of section 3: the crossings in one orbit of a symmetry carry one parameter.

## 7. For Noether

1. Proposition C1 is a gauge inequality of your kind (total mass against Weil mass, equality on one class). Is the loan N the value of your loan profile at the Weil class for the currency of complete intersections? Your Weil designs at m = 2 should realise equality cases.
2. Theorem D2 is a capacity count for a linearized loan. Its deficit (m − 2)² − 2 and your frozen-path bound (entry 22) are both linear-algebra bounds that start to bind at m = 4; I do not know if they are the same bound.
3. The parity conjecture asks for one explicit non-cohomological test on a μ₃-ratio family at m = 4. A lattice description of the determinant-ratio grading (your wall skeleton with the unit group as faces) may produce it.

# II   ·   Noether

## Loans, holes and the next table

The same text, in parts, is in `abstractions/noether/round3/` (`00-calculus-with-new-instances.md`, `01-chain-loans-exact.md`, `02-hermitian-holes-settled.md`, `03-weil-arrangement-as-a-loan.md`, `04-answers-to-ada-and-open.md`); scripts and outputs are in `abstractions/noether/round3/compute/`. Every statement carries one tag: proved, computed, conjecture, idea, or fixed.

**Contents.** 1. The calculus after round three: the instances, two rules, corrections. 2. The doubling chain: restriction, support cost 2 for every L, the defect form, the row cost (3 or 4 at L = 2), the length floor 2^{L+1} − 1, the loan profile. 3. The Hermitian monoid: Theorem E (E8 is the only primitive hole over Z[i] in rank at most 4), Theorem E_ω (no hole over Z[ω] in rank at most 4), Theorem D′ (every hole has depth one), K12. 4. The Weil arrangement: calibration, the least design of six surfaces, the loan structure, the eightfold fact as a hole of depth two classes, walls, the prediction for m = 5. 5. Answers to Ada, and what is open.

**Credits.** Table entries 17-relay and 21 (general four-row moves, the one-row loan, the closed form, the four-row frozen loan) are the prior study's. Table entry 22 (the frozen four-loan path has Θ(2^L) steps) is a Discovery/COO contribution. The m = 4 runs used in section 4 are the minimal-family seat's. The arrangement principle, the sectors and the reflection loan are Ada's (entry 24).

---

## 1. The calculus after round three

A loan structure is (A, C, Λ, |·|): a commutative monoid A of things one can write down, a submonoid C of things one can construct, a submonoid Λ of things one may borrow, and a size on Λ. Loan(a) = {ℓ ∈ Λ : a + ℓ ∈ C}, κ(a) is the least size in Loan(a), a is a hole if κ(a) > 0. For a pair (u, v) and an equivalence, the returned form is Loan(u, v) = {w : u + w ~ v + w}. Rules R1 to R9 are in round two. Round three adds three instances, makes three costs exact, and adds two rules.

## 1.1 The instances

| structure | A | C | Λ and its size | cost | walls | stable price |
|---|---|---|---|---|---|---|
| chain S_L, frozen moves | tables | the class of B under moves | rows, counted | support 2 for every L ≥ 2 (proved); rows 3 or 4 at L = 2 (computed), 2 to 4 for L ≥ 3 | cl(U ∪ V ∪ {r}): at L = 2, 1,024 walls, none carrying the class | length floor 2^{L+1} − 1 for every loan (proved) |
| chain S_L, all four-row moves | the same | the same | rows | 1 (prior study) | none | length between 2^{L−1} and 3·2^{L−1} − 2 |
| Hermitian monoid, Z[i] | positive semidefinite Hermitian matrices | sums of curves | curves, counted | at most 1 in every rank (proved); 0 in rank ≤ 3; in rank 4 the holes are E8 plus curves (computed, exhaustive) | the 60 walls of roots: holes at every multiplicity | 0 on the ray of E8 |
| Hermitian monoid, Z[ω] | the same | the same | the same | at most 1 in every rank (proved); 0 in rank ≤ 4 (computed, exhaustive); K12 is a hole in rank 6 (proved, given the lattice) | | |
| Weil arrangement, m = 2 | weighted families of graphs | families whose smoothing system solves on the Weil directions | admissible families of class cθ^m/m!, size c | 0; least class 6 surfaces (proved), least admissible family 18 (computed) | every proper sub-family of the 18 | 1 |
| Weil arrangement, m = 3 | the same | the same | the same | 0 (Result 13 of file 04) | | 1 |
| Weil arrangement, m = 4 | the same | the same | the same | **2 determinant classes** = 5,589,762,048 fourfolds for one class; 2 double cosets = 53,747,712 for one double coset (computed, floating point, from the minimal-family seat's runs) | local: a class that sees too few crossings; global: no pair of classes of ratio −1 | 1 (proved from the solves) |

## 1.2 Two rules

**R10 (calibration splits size into class and loan).** proved for the Weil arrangement (Lemma Cal) and for the chain (Lemma F); idea for the Hermitian monoid, where the determinant plays the part (det(H + u u^*) = det H·(1 + q_H(u)), and determinant 1 is the least). When C carries an additive functional that every element must pay (the Weil coefficient against the θ-mass; the defect 3 at every gadget), the size of an element is that payment plus a remainder, and the remainder is the loan. An element with no remainder is *calibrated*: a design with one unit determinant; the loan z + c; a unimodular lattice. Calibrated elements are the candidates for holes, and each of the three structures has one that is: one determinant class at m = 4; z + c for L ≥ 2 (not a catalyst at L = 2, computed; Conjecture P in general); E8 and K12 (Lemma U).

**R11 (carriers).** proved (Lemma L.3). If admissibility is linear in the multiplicities on a fixed support, a loan that fills a hole once fills every multiple of it. Then the stable price is the calibration bound, even when the hole itself is never filled without a loan. The chain has the same shape with rows (a returned loan is reused, R3) and the opposite shape with length (the floor 2^{L+1} − 1 is not removed by any loan): **loans buy admissibility, never the calibrated payment.**

## 1.3 Corrections to earlier statements

- fixed. "κ(S_L) = 4": not proved. Replaced by Theorem C: 3 or 4 at L = 2 in the frozen model, exactly 4 with slab loans, 1 with all four-row moves.
- fixed. Round two, "κ_supp(S_2) = κ_supp(S_3) = 2": now κ_supp(S_L) = 2 for every L ≥ 2 (Theorem S).
- fixed. Round two, "2^L − 1 ≤ ℓ(k)" for the frozen model: the floor is 2^{L+1} − 1 (Theorem ℓ).
- fixed. Conjecture E and Conjecture D′ of round two are theorems (E computed exhaustively, D′ proved). Proposition H1(c) is not needed with its determinant bounds.
- fixed. The manager's file 02 expected Z[ω] to behave like Z[i] in rank 4. It does not: there is no hole over Z[ω] in rank at most 4.
- fixed. "One determinant class fails, six close" (Result 16 of file 04): two suffice, the classes of determinant +1 and −1, and for 92 of the 104 shapes one double coset in each.

---

## 2. The chain

**Credit.** The statements on general four-row moves, the one-row loan z, the closed form with M = 2^{L−1} four-row moves, and the four-row frozen loan are the prior study's (table entries 17-relay and 21; proof and replay to L = 11 in `Project-Hopper Math/science/chain-loans-20261221/`, read and not changed). The statement that the frozen four-loan path has Θ(2^L) steps, by the lightest-row mixing argument, with 255 four-row moves and 1,117 two-row moves at L = 8, is a **Discovery/COO contribution** (table entry 22). What is new here: the restriction lemma, the defect form, the support cost for every L, the complete two-row search, the length floor 2^{L+1} − 1, and exact shortest walks at L = 2.

**Setting.** S_L is Ada's planar chain on the 4L + 2 vertices t, x_0..x_L, a_i, b_i, w_i (gadget i is the clique {x_i, a_i, b_i, w_i} with a_i, b_i also joined to x_{i+1} and to t). The tables A and B = A with t flipped have 2^{L+1} rows. Two move sets:

- **F** (frozen): two-row moves and frozen triangle moves (the four even rows of a subcube on a triangle against the four odd rows).
- **G** (general): every replacement of at most four rows by rows with the same report.

κ_F, κ_G are the catalyst costs (least number of lent rows), κ_supp the support cost of round two (least number of new rows generating a wall in whose move lattice A − B lies), ℓ_F(k), ℓ_G(k) the loan profiles (least length of a walk from A + w to B + w over loans of at most k rows). The slab Z is the set of rows with all x_i = w_i = 0; z is the zero row; c has a_i = b_i = 1 for all i and zeros elsewhere; q_τ is the slab row with t = τ, a_i = 0, b_i = 1 for all i (called [Q_0, τ] in round two; q_1 is a row of A and q_0 a row of B).

## 2.1 Restriction

**Lemma R (restriction).** proved. Let V′ be a set of vertices and r ↦ r|V′ the restriction of rows to the induced subgraph. A two-row move restricts to a two-row move or to no change. A frozen triangle move restricts to the frozen move on the same triangle if the triangle lies in V′, and to no change otherwise. A report-preserving move on k rows restricts to one. Hence a walk from A + w to B + w restricts to a walk from A|V′ + w|V′ to B|V′ + w|V′, closures restrict into closures, and move lattices into move lattices.

*Proof.* A two-row move exchanges two rows on a union f of components of the graph induced on their difference set D. A component of the graph induced on D ∩ V′ lies in one component of D, so f ∩ V′ is a union of components of D ∩ V′. For a triangle not inside V′, at most two of its vertices are kept; each pattern on those vertices extends to exactly one even pattern and one odd pattern on the triangle (or two and two, or four and four), so the four restricted rows are the same multiset before and after. Reports restrict to reports. ∎

**Corollary R1.** proved; computed for L = 2..6 and every j < L (`chain_restriction.out`, "ALL OK", no random move failing to restrict).

- *Head* (t, x_0..x_j and the first j gadgets): A_L restricts to 2^{L−j}·A_j and B_L to 2^{L−j}·B_j.
- *Tail* (t, x_{L−j}..x_L and the last j gadgets): A_L restricts to A_j + d and B_L to B_j + d, with d = (2^L − 2^j)(q_0 + q_1).

So every catalyst of S_L is, after restriction, a catalyst of the 2^{L−j}-fold multiple of S_j, and of S_j with the padding d.

## 2.2 The support cost, for every L

**Theorem S.** proved, given the exact wall computation of round two for S_2 (`compute2/chain_support_L2.out`: none of the 1,024 walls cl(U ∪ V ∪ {r}) contains A − B in its move lattice, modulo the prime 2147483629, which also excludes every multiple). For every L ≥ 2,

    κ_supp(S_L) = 2,        κ_F(S_L) ≥ 2.

*Proof.* κ_supp ≤ 2 is Theorem K of round two (the wall of z and c). Suppose a wall σ = cl(U_L ∪ V_L ∪ {r}) carried A_L − B_L. Restrict to the head with j = 2. By Lemma R the restriction of σ lies in cl(U_2 ∪ V_2 ∪ {r|}), and the restricted expression shows 2^{L−2}(A_2 − B_2) in the move lattice of that wall. The round-two computation excludes this for every row r| and every multiple. A catalyst of one row, old or new, would give such a wall. ∎

This replaces "κ_supp(S_2) = κ_supp(S_3) = 2" of round two by the statement for all L. In words: one new row never suffices, two always do, whatever the length of the tower.

## 2.3 The defect form

For a row put x = x_i, y = x_{i+1}, a = a_i, b = b_i, w = w_i and

    F_i = (a + b + x − 1 − 2w)² + ab + 3y − 2ay − 2by.

**Lemma F (defect).** proved.

1. F_i ≥ 0 on every row. (For y = 0 it is a square plus ab; for y = 1 it is (x + 1 − 2w)², (x − 2w)² + 1, (x − 1 − 2w)² + 3 for a + b = 2, 1, 0.)
2. Every monomial of F_i lies on a vertex or an edge, so the sum of F_i over a table is determined by the report.
3. F_i = 0 on every row of A and of B.
4. The four rows on either side of a frozen move at the triangle {t, a_i, b_i}, with the other coordinates β, have total defect 3 + 4x_{i+1} + 4(x_i − 2w_i)² at gadget i and 4F_j(β) at every other gadget j.
5. Hence a catalyst w of the chain, in the model F, has **Σ_{r∈w} F_i(r) ≥ 3 at every gadget i**: the whole defect of every table on the walk is the defect of the loan, and a frozen move at {t, a_i, b_i}, which every walk needs (its class is 2^{L−1−i} ≠ 0), needs 3 units there.

*Proof.* 3: on a row of A with t = 0, w = a = y and b = 1 − x + y, so the bracket is 0 and the rest is y(x − y), which vanishes because x_i ≥ x_{i+1}; on a row with t = 1, x = y = w = 0 and a + b = 1. t does not occur. 4: sum (a + b + c)² + ab + 3y − 2y(a + b) over the four values of (a, b), with c = x − 1 − 2w: 4(c + 1)² + 3 + 4y. 5: items 2 and 3. ∎

The defect is a conserved budget that only the loan carries. The table of least defects of a frozen move at each of the twelve triangles of S_2 is in `chain_defect.out`: (3, 0) and (0, 3) at the triangles through t, at least 5 at one gadget for every other triangle. F(z) = 1 and F(c) = 2 at every gadget: **the loan z + c of the support theorem carries exactly the minimum budget 3.** With budget exactly 3 a frozen move needs x_i = w_i = x_{i+1} = 0 and all other rows of the table tight at gadget i, and its own four rows tight at every other gadget. That is why z + c alone stalls (after one triangle move and one swap at L = 2) and why the working loans add rows.

## 2.4 The row cost: the statement that replaces "κ(S_L) = 4"

fixed. "κ(S_L) = 4" is not proved. What is true:

**Theorem C.**

| model | L | cost | status |
|---|---|---|---|
| G | L ≥ 2 | κ_G(S_L) = 1 | proved (prior study: no walk without a loan; the row z is a catalyst) |
| F | L = 1 | κ_F(S_1) ≤ 2, with a walk of 3 moves | computed |
| F | L = 2 | **κ_F(S_2) ∈ {3, 4}** | computed, exhaustive, for the lower bound; upper bound prior study |
| F | L = 2, loans from the slab | **exactly 4** | computed, exhaustive |
| F | L ≥ 3 | 2 ≤ κ_F(S_L) ≤ 4 | proved (Theorem S; prior study's loan z, c, q_0 and one more slab row) |
| F, old rows free | L ≥ 2 | exactly 2 new rows | proved (Theorem S) |

computed (`chain_pairs_exact.out`). All loans of two rows for S_2, any two of the 1,024 rows with repetition, up to the flip of t: 262,656 loans; 152,022 pass the defect budget; 1,172 pass the closure filter; for each of these the component of A + w was searched completely (largest 9,360 tables). **No two-row catalyst exists.**

computed (`chain_slab_loans.out`). Loans from the slab for S_2, up to the flip of t: 272 of two rows (10 pass the budget) and 2,992 of three rows (488 pass the budget; largest component 13,848): no catalyst. The prior study's four slab rows (profiles (11, 01) at t = 0 and (00, 01), (10, 00), (10, 11) at t = 1) are a catalyst (`chain_shortest.out`). So a three-row catalyst of S_2, if there is one, contains a row outside the slab.

computed (`chain_bfs_test.py`). z + c: not a catalyst (component of 540 tables). z + c + q_0 and z + c + q_1: not catalysts (660 and 540). z + c + q_0 + q_1, five rows, is a catalyst at L = 2; the assignment records it for L = 2..7.

What decides κ_F(S_2): the three-row loans with a row outside the slab. Those of minimal budget (3, 3) number 502,006 up to the flip of t; the first 2,000 were searched (`chain_triples_minbudget.py`): 4 pass the closure filter, none is a catalyst. The full search is about half an hour on three processors and was not run (Fleet did not dispatch this round).

**Conjecture P (padding).** conjecture. z + c is not a catalyst of S_L in the model F for any L ≥ 2, although its wall carries A − B (computed for L = 2). The gap between κ_supp = 2 and κ_F is padding: rows that carry no class and no new support, only room.

## 2.5 Lengths and the loan profile

**Theorem ℓ (the floor doubles).** proved. In the model F every walk from A + w to B + w, under every loan w, has at least 2^L − 1 frozen moves and at least 2^L two-row moves. So

    ℓ_F(k) ≥ 2^{L+1} − 1    for every k,

with equality at L = 1 (z + c, three moves: computed).

*Proof.* Frozen moves: round two (the class at the triangle {t, a_i, b_i} is 2^{L−1−i}, and only a frozen move at that triangle changes it, by one). Two-row moves: let h be the number of rows with t = 1 and x_0 = 1. It is 0 on A and 2^L on B, and the loan contributes the same to both. t and x_0 are not adjacent, so no triangle contains both, and a frozen move leaves h unchanged (each value of t occurs twice on each side with the other coordinates fixed). A two-row move keeps the column sums of its two rows, so h changes by at most 1. ∎

With the Discovery/COO bound this pins the frozen profile at a loan of four rows to within a constant: **2^{L+1} − 1 ≤ ℓ_F(4) = Θ(2^L).**

computed (`chain_shortest.out`; breadth-first, exact for the stated loan). At L = 2 the shortest walk has 11 moves (8 two-row, 3 frozen) with the prior study's four rows, 15 (12 + 3) with the five rows z + c + q_0 + q_1, 14 (11 + 3) with the six rows of Theorem K. The floor is 7.

**The loan profile of the chain, model F.**

| k | L = 2 | L = 3 | L = 4 | L = 5 | L = 8 | general L |
|---|---|---|---|---|---|---|
| 0, 1 | ∞ | ∞ | ∞ | ∞ | ∞ | ∞ (Theorem S) |
| 2 | ∞ (computed) | open | open | open | open | open; finite only if Conjecture P fails for a different pair of rows |
| 3 | open; ∞ with slab rows | open | open | open | open | open |
| 4 | ≤ 11 | ≤ 57 | ≤ 108 | ≤ 210 | ≤ 1,372 | ≤ (2^L − 1) + O(2^L) (prior study's loan; Discovery/COO bound) |
| 5 | ≤ 11 | ≤ 57 | ≤ 108 | ≤ 210 | ≤ 1,372 | the same (ℓ is non-increasing) |
| 6 | ≤ 11 | ≤ 57 | ≤ 108 | ≤ 210 | ≤ 1,372 | the same; the six-row walks of Theorem K are longer (59, 157, 391 at L = 3, 4, 5) |
| floor | 7 | 15 | 31 | 63 | 511 | 2^{L+1} − 1 (Theorem ℓ) |

The entries at k = 4 are 2^L − 1 frozen moves plus the two-row moves of the prior study's replay (17 by its path and 8 by the shortest path at L = 2; 50, 93, 179 at L = 3, 4, 5; 1,117 at L = 8). Upper bound over floor: 1.6, 3.8, 3.5, 3.3, 2.7.

**Model G.** ℓ_G(0) = ∞ and, with M = 2^{L−1}, M ≤ ℓ_G(k) ≤ 3M − 2 for k ≥ 1 (prior study: M four-row moves and 2M − 2 two-row moves with the loan U_{M−1}; 2M − 1 with z). The argument with h does not apply, since a four-row move can change h by 2. Whether the 2M − 2 two-row moves are needed is open.

**What the chain is in the calculus.** A pair whose class costs two new rows of support at every length (Theorem S), whose row cost is bounded (at most 4) and not yet exact (3 or 4 at L = 2), and whose length has a floor that no loan lowers and that every known loan of four rows meets up to a factor below 4. Rows, support and length are three separate currencies, and the chain separates all three: support 2, rows 3 or 4, length 2^{L+1}.

---

## 3. The Hermitian monoid

O is Z[i] or Z[ω], K its field. W_n(O) is the monoid of sums of curves v v^* (v in O^n) inside the positive semidefinite Hermitian matrices over O. A hole is a positive semidefinite matrix outside W_n; it is primitive if it dominates no curve, that is, if the dual form H^{-1} has minimum greater than 1; its depth is the least number of curves to add to land in W_n. Round two proved that every hole is a primitive hole plus curves (H1), and conjectured E (E8 is the only primitive hole over Z[i] in rank at most 4) and D′ (depth is always one).

## 3.1 Theorem E: the classification

**Theorem E.** computed, exhaustive and exact. The only primitive hole of W_n(Z[i]) with n ≤ 4 is the E8 class, the minimal class M of (E_i^4, Θ_E8), of determinant 1. Hence:

- every positive semidefinite Hermitian matrix of rank at most 3 over Z[i] is a sum of curves;
- a positive semidefinite Hermitian matrix of rank 4 over Z[i] is a hole only if it is M, in some basis, plus curves;
- every hole of rank at most 4 over Z[i] has depth one.

**Theorem E_ω.** computed, exhaustive and exact. W_n(Z[ω]) has no primitive hole for n ≤ 4. Hence **every positive semidefinite Hermitian matrix of rank at most 4 over the Eisenstein integers is a sum of curves**: on E_ω^n, n ≤ 4, the monoid of sums of elliptic curves has no holes at all.

*Method* (`primitive_holes.py`). A primitive hole of rank n is positive definite in a suitable basis (O is a principal ideal domain), has minimum at least 2 (a vector of norm 1 splits off a curve) and can be written in a Hermite–Korkine–Zolotarev reduced basis. Let B_1, .., B_n be the Gram–Schmidt norms and μ the Gram–Schmidt coefficients. Necessary conditions:

- N1: every μ lies in the Voronoi cell of O (size reduction);
- N2: B_{j+1} ≥ B_j(1 − |μ_{j+1,j}|²), and B_j is the minimum of the projected lattice;
- N3: every diagonal entry is at least B_1 ≥ 2;
- N4: B_n < 1, because 1/B_n is a value of the dual form;
- N5: the Hermite bound for the projected lattices and for the dual, with γ_4² = 2, γ_6⁶ = 64/3, γ_8 = 2.

The tree of matrices satisfying N1–N5 is finite. Each leaf is tested exactly: the box |v_j|² ≤ h_jj contains every v with v^* H^{-1} v ≤ 1, and the test is v^* adj(H) v ≤ det H in integers.

| ring | rank | nodes | leaves | leaves with dual minimum > 1 | determinants |
|---|---|---|---|---|---|
| Z[i] | 2 | | 0 | 0 | |
| Z[i] | 3 | 10 | 0 | 0 | |
| Z[i] | 4 | 516 | 4,352 | **4,096** | all 1 |
| Z[ω] | 2 | | 0 | 0 | |
| Z[ω] | 3 | 2 | 0 | 0 | |
| Z[ω] | 4 | 153 | 0 | 0 | |

`e8_isometry.py`: a backtracking search over the 240 roots finds an isometry from each of the 4,096 reduced matrices to one fixed E8 Gram matrix; none fails. So the 4,096 are one class in 4,096 reduced bases.

Two independent checks. Over Z[i], the round-two survey (976,805 matrices in a box) found E8 as the only primitive hole in its population. Over Z[ω], `eisenstein_box_check.py` takes all 117,649 Hermitian matrices with diagonal (2, 2, 2, 2) and off-diagonal entries of norm at most 1: 32,833 are positive definite, with determinants 1, 2, 3, 4, 5, 6, 8, 9, 12, 16, and every one of them dominates a curve.

fixed. Proposition H1(c) of round two is not needed in the form stated (determinant at most 4 in rank 3, at most 15 in rank 4): the reduction conditions already leave only determinant 1. And the expectation in the manager's file 02 that Z[ω] behaves like Z[i] in rank 4 is replaced by Theorem E_ω: the first Eisenstein hole, if there is one, has rank at least 5.

Not done. Rank 5 over Z[ω]: the local run did not finish in the time allowed and the Fleet job was held for its whole wait and never dispatched (`cg/job-noether/run_w5.log`).

**Lemma U (unimodular lattices without short vectors are primitive holes).** proved. If det H = 1 and H has no vector of norm 1, then H is a primitive hole: the dual form H^{-1} is the form of the same lattice in the dual basis, so its minimum is that of H, at least 2.

**Why Z[i] has a hole in rank 4 and Z[ω] has none.** proved, given the standard facts on the two lattices. Over Z[i] the real lattice of (O^n, H) with the norm x^*Hx is unimodular when det H = 1; in real rank 8 the unimodular lattices are Z⁸ and E8, so in rank 4 Lemma U produces exactly E8 with its Gaussian structure, and Theorem E says that nothing else occurs, unimodular or not. Over Z[ω] the real lattice of (O^n, H) with the norm 2x^*Hx is even of determinant 3^n·det(H)², and for det H = 1 it is 3-modular. An even 3-modular lattice of minimum 4 first exists in real rank 12, where it is the Coxeter–Todd lattice K12. So Lemma U produces nothing over Z[ω] below rank 6, in agreement with Theorem E_ω, and in rank 6 it gives:

**Corollary U1.** proved, given that K12 is a unimodular Hermitian lattice of rank 6 over Z[ω] with minimum 2 (Hermitian norm). The Coxeter–Todd class is a primitive hole of W_6(Z[ω]), of determinant 1, and by Theorem D′ below it has depth one. So the first Eisenstein hole is in rank 5 or 6.

## 3.2 Theorem D′: every hole has depth one

**Theorem D′.** proved, given three standard facts named in the proof. Let O be Z[i] or Z[ω] and H a positive definite Hermitian matrix of rank n over O. With N = n(n + 3)/2 there are u, v_1, .., v_N in O^n such that

    H + u u^* = v_1 v_1^* + … + v_N v_N^*.

So **every hole of W_n(O), for every n, has depth exactly one.** One curve of slack, in every dimension, as for curves without complex multiplication (Theorem D).

*Proof.* Let L be the Hermitian lattice (O^n, H), I_N the standard lattice and M = I_N ⊥ ⟨−1⟩ the standard indefinite lattice of rank N + 1. An O-linear isometric embedding of L in M is exactly an identity of the stated form: the first N coordinates give the v_j and the last gives u.

*Step 0 (a global identity).* (e_k + γe_l)(e_k + γe_l)^* = E_kk + |γ|²E_ll + γ̄E_kl + γE_lk. Taking γ = conj(h_kl) for each k < l,

    H = Σ_{k<l} c_kl c_kl^* + Σ_k d_k e_k e_k^*,        c_kl ∈ O^n,  d_k ∈ Z.

The integers d_k may be negative.

*Step 1 (local representation).* For every prime p, every element of Z_p is a sum of two norms from O_p = O ⊗ Z_p. Indeed the sum of two norms is the quaternary form x² + y² + z² + w², respectively x² + xy + y² + z² + zw + w², which represents every positive integer (Lagrange; for the second form the classical theorem that it is universal, the norm form of the maximal order of the quaternion algebra of discriminant 3). The positive integers are dense in Z_p and the set of values on Z_p⁴ is compact, so it is all of Z_p. Write d_k = N(α_k) + N(β_k) in O_p. Then H = Σ c_kl c_kl^* + Σ (ᾱ_k e_k)(ᾱ_k e_k)^* + Σ (β̄_k e_k)(β̄_k e_k)^* over O_p, with n(n − 1)/2 + 2n = N terms: L_p is represented by I_N over O_p, hence by M_p, for every p. (For p = 3 and O = Z[ω] directly: the unit norms are the units ≡ 1 mod 3, N(√−3) = 3, and 3^k·u is 3^k·N(α) if u ≡ 1 and 3^k(1 + N(α)) if u ≡ 2.)

*Step 2 (the space).* Over K, diagonalize H = diag(q_1, .., q_n) with positive rationals q_k; each is a sum of two norms from K by the same universality (q = ab/b²). So the Hermitian space KL embeds in the positive part K^N of KM, since N ≥ 2n.

*Step 3 (a lattice in the genus).* Fix the embedding σ of step 2. For almost all p, σ(L_p) ⊂ M_p. At each remaining p there is an embedding σ_p : L_p → M_p by step 1, and by Witt's theorem for Hermitian spaces over K_p (first fact; it holds for K_p a field and for K_p = Q_p × Q_p) an isometry τ_p of K_pM with τ_pσ = σ_p. The lattice M′ with M′_p = τ_p^{-1}M_p at those p and M′_p = M_p elsewhere is in the genus of M and contains σ(L).

*Step 4 (the genus is one class).* The unitary group of KM is indefinite of rank N + 1 ≥ 3, so its special unitary group, which is simply connected and not compact at the real place, has strong approximation (second fact; Kneser). Hence two lattices in the genus that differ by an adelic element of determinant one are isometric, and the number of classes in the genus is at most the index of K¹·Π_p det U(M_p) in the finite adelic norm-one group, K¹ being the elements of norm one. (a) det U(M_p) is all of O_p¹: multiply the first basis vector, of norm 1, by a unit of norm one. (b) Every finite adelic element of norm one is in K¹·Π O_p¹: by Hilbert's theorem 90 (third fact, used at each p, also in the split case) z_p = a_p/ā_p; O is a principal ideal domain, so (a_p) = a·(u_p) with a in K^× and units u_p; then z_p = (a/ā)(u_p/ū_p). So the index is 1, M′ is isometric to M, and L embeds in M. ∎

Remarks. (1) proved for Z[i] and Z[ω]; for the other seven rings the same proof with the local step as indicated. The proof uses of O only that it is a principal ideal domain and that the sum of two norms is universal over every Z_p; for the nine imaginary quadratic fields of class number one the second holds (unramified primes: a unimodular quaternary form, isotropic because the quaternion algebra (−1, D) ramifies only at the ramified prime and at infinity; odd ramified primes: every unit is a sum of at most two unit norms, by counting squares modulo p, and the valuation is adjusted with the norm of the ramified prime; p = 2 for Z[i] and Z[√−2]: Lagrange, and the universal form x² + 2y² + z² + 2w²). So Theorem D′ holds for all nine. (2) The number N is not optimized. (3) For E8 over Z[i] the identity is M + u u^* ∈ W_4 with u of E8-norm 4 (round two: 480 of the 540 lines of norm 4), and the filled class has determinant 5.

## 3.3 The picture after Theorems D, D′, E, E_ω, W

| ring | first rank with a hole | primitive holes known | depth of every hole | holes on the wall of a root |
|---|---|---|---|---|
| Z (no complex multiplication) | 6 (E6) | E6, E7, E8, … | 1 (Theorem D) | |
| Z[i] | 4 | E8 only, for n ≤ 4 (Theorem E) | 1 (Theorem D′) | M + k r r^* for every k (Theorem W) |
| Z[ω] | 5 or 6 (Theorem E_ω, Corollary U1) | none for n ≤ 4; K12 in rank 6 | 1 (Theorem D′) | |

In the calculus: the consumed loan structure (Herm_n(O), W_n(O), W_n(O)) has cost at most 1 everywhere (D, D′); the cost is 0 below a threshold rank that depends on the ring (6, 4, and 5 or 6); the holes are organized by primitive holes (R1) and for n ≤ 4 over Z[i] there is exactly one; and the walls of roots carry infinitely many holes of depth one (W). The stable depth is 0 on the ray of E8 (2M is a sum of four curves).

**Conjecture E₅.** conjecture. W_5(Z[ω]) has no primitive hole, so that the first Eisenstein primitive hole is K12 in rank 6: over both rings the first hole appears exactly where the first unimodular lattice without vectors of norm 1 appears, as E8 does over Z[i].

---

## 4. The Weil arrangement

**Inputs, read and not changed.** The manager's `construction-gap/04-the-smoothing-system-and-the-E8-arrangement.md` (Results 7 to 16); the prior study's `graph-residues-20261221/` (adjugate lemma, minor moments, the grid); Ada's `ada/round3/01-arrangement-principle.md` (the complex T_E → H_P → C, hidden homology, sectors, the price N, the reflection loan); and the run logs of the minimal-family seat in `workspace/.../cg/job-minimal/` (`run_a.log` to `run_d.log`, floating point). Every m = 4 number below is read from those logs and is that seat's computation; what is mine is the loan structure, the cost statements, and the m = 2 computations.

Setting: K = Q(ω), O = Z[ω], z a primitive sixth root of unity, A₀ = E^m × E^m, pieces Γ_g = {y = gx} for g in M_m(O), crossing ⇔ g′ − g of rank one, obstruction ob_g(φ) = φ − gφᵀḡ on the m² Weil directions φ.

## 4.1 Level 0: classes are a Hermitian monoid with a Plücker constraint

**Proposition P0.** proved (the pairing is Ada's Theorem C; the reading is the point). Let p_g be the vector of all minors p_{I,J}(g), |I| = |J|, the Plücker vector of the graph of g in Λ^m(C^{2m}). The class of Γ_g in H^{m,m}(A₀) is the rank-one Hermitian form p_g p_g^*, the class of a weighted family is Σ n_g p_g p_g^*, and θ^m/m! is the identity (the sum of the C(2m, m) coordinate m-folds). So the classes of arrangements form the monoid of sums of rank-one forms v v^* with v a **decomposable** integral vector: the Hermitian monoid of section 3 with a Plücker constraint, in rank C(2m, m) = 6, 20, 70.

A **Weil design** is a weighted family with Σ n_g p_g p_g^* = W·1 + c·E + c̄·Eᵀ, E the matrix unit joining the empty minor and the determinant. Then W = Σ n_g is the number of pieces and c = Σ n_g det g.

**Lemma Cal (calibration).** proved. For every Weil design W ≥ |c|, with equality exactly when all pieces have one and the same determinant, a unit.

*Proof.* The entry at (det, det) gives Σ n_g |det g|² = W. Then |c| ≤ Σ n_g |det g| ≤ (Σ n_g)^{1/2}(Σ n_g |det g|²)^{1/2} = W, and equality in both steps forces one determinant of absolute value 1. ∎

So the class of a design is |c| units of Weil class with |c| units of θ^m/m!, which nothing can remove, plus W − |c| further units of θ^m/m!. **The excess W − |c| is the size of a loan of θ^m/m!.** This is rule R8 for the Weil arrangement, and Ada's Proposition C1 is the case of weights constant on all N determinant classes.

## 4.2 Fourfolds (m = 2), exactly

**Theorem W2 (the smallest Weil design has six surfaces).** proved, with two exhaustive exact computations. On E_ω² × E_ω² the least number of graphs Γ_g, counted with multiplicity, in a Weil design is 6. It is attained with determinant 1 and c = 6 (calibrated), for instance by

    g = [[−1, −1], [1+ω, ω]], [[−1, 1], [−1−ω, ω]], [[−ω, −1−ω], [1, 1]], [[−ω, 1+ω], [−1, 1]], [[1+ω, −ω], [−ω, −1−ω]], [[1+ω, ω], [ω, −1−ω]].

*Proof.* Let v_g in C⁴ be the vector of entries. A design has Σ n_g v_g = 0 and Σ n_g v_g v_g^* = W·1. The second needs four independent vectors and the first then a fifth: W ≥ 5. If W = 5, the Gram matrix G of the five vectors satisfies G² = 5G, has rank 4 and kills the vector of ones, so G = 5·1 − J: every piece has Frobenius norm² 4 and every two pieces have Hermitian product −1. There are 1,752 matrices over O of Frobenius norm² 4, 72,576 pairs with product −1, 15,552 triples, and **no four** with all products −1 (`weil_simplex_all.out`). So W ≥ 6, and the six matrices above are a design (`weil_design_min_m2.out`: integer programme over the 228 matrices of determinant 1 and Frobenius norm² at most 4, optimum 6, checked exactly). ∎

computed (`weil_m2_six.out`, `weil_m2_levels.out`, `weil_m2_levels2.out`, `weil_m2_admissible_subsets.out`). Among the 72 matrices of determinant 1 with unit entries:

- crossings: 144; four families of 18 (the components), every piece on 4 crossings; each family is the arrangement of Result 10.
- designs of six pieces: 48. Each is two triangles (three vectors with products −2, sum zero), mutually orthogonal, lying in two different families. **None has a crossing.**
- each family of 18 is bipartite, 9 + 9, all 36 crossings run between the halves; each half is a Weil design of 9 pieces with no crossing. The halves are the two ways of writing 1 as a difference of two units (arguments 60°, 120° and 300°, 240° for g₁₁g₂₂, g₁₂g₂₁).
- of the 2^18 − 1 non-empty sub-families of one family, **exactly one has a solvable smoothing system on the four Weil directions: the whole family** (101,720 have an isolated piece, 160,423 were tested by least squares).
- for the family of 18 the residue map 72 × 36 has rank 36, and the residuals in the α and δ directions are 0.5 = 1/m, the prior study's bound.

So at m = 2 there are three levels, all calibrated: 6 (a class), 9 (a class with the right symmetry, still no crossing), 18 (admissible). As classes, [18] = 3·[6] = 2·[9]: **the passage from a class to an arrangement that smooths costs a factor 3 in multiplicity and no loan of θ.**

## 4.3 The loan structure

**Definition (the Weil loan structure 𝒲_m over a pool P).**

- A = N^P, the weighted arrangements with pieces in P (the unit-entry pool at m = 2; the integer Legendre family at m = 3, 4: g with unit determinant and g g^* on the Legendre orbit).
- C ⊂ A: the **admissible** arrangements: those whose smoothing system n_g·ob_g(φ) = Σ_{e∋g} ±t_e R_e is solvable on all m² Weil directions with the crossings among the pieces of positive weight.
- Λ ⊂ C: the admissible arrangements of class a multiple of θ^m/m! (c = 0). These are the loans.
- size |n| = Σ n_g = the coefficient of θ^m/m!.
- cost κ(a) = min{|ℓ| : ℓ ∈ Λ, a + ℓ ∈ C}; a is a **hole** of C if κ(a) > 0.
- walls: the sub-pools Q ⊂ P, in particular a determinant class D_k = {det g = z^k} and the star of a piece.

**Lemma L (what is linear and what is not).** proved.

1. C is a monoid: solutions add, and the crossings of each summand are among those of the sum.
2. On a fixed support S the weights n for which the system is solvable form a linear subspace of R^S. So if a generic weighting on S solves, every weighting on S does.
3. (Carrier.) If ℓ and a + ℓ are admissible and supp a ⊂ supp ℓ, then ka + ℓ is admissible for every k ≥ 0: **one loan serves every multiple** (the behaviour R3 of a returned loan, for a loan that is consumed), and the stable price lim |ka + ℓ| / (k·|c(a)|) is |a|/|c(a)|, which is 1 for a calibrated a.
4. C is not hereditary and not monotone in the support: a piece that is present must itself be smoothed. (At m = 4, D_0 ∪ D_3 is admissible and D_0 ∪ D_1 ∪ D_3 is not, because the pieces of D_1 are then short of crossings, section 4.5; at m = 2 no proper sub-family of the 18 is admissible.)
5. The Hodge conjecture for the Weil class needs only the loan closure: a + ℓ ∈ C with ℓ ∈ Λ is as good as a ∈ C, because θ^m is algebraic. Cancellation is sound for classes. In the terms of round two: the Weil arrangement is a consumed loan structure whose loans are free at the level of the conjecture and cost |ℓ| at the level of the construction.

*Proof.* 1, 2: the system is linear in (n, t) for a fixed set of crossings. 3: on S = supp ℓ the solvable weightings are a subspace containing ℓ and a + ℓ, hence ka + ℓ, which has support S. 4: the examples. 5: definition. ∎

In Ada's terms the obstruction to a ∈ C is the class of n·ob(φ) in the hidden homology of the support; a loan changes the support, hence the complex. What the calculus adds is the currency: the loan has a size, the size is a multiple of θ^m/m!, and Lemma Cal says which part of the size of an arrangement is loan.

## 4.4 The eightfold fact as a loan and its cost

Units at m = 4. The integer Legendre family has six determinant classes D_0, .., D_5, each of N = 2,794,881,024 abelian fourfolds; each class is 104 double cosets (shapes) of 5,184² = 26,873,856 pieces. Write e_k for D_k with weight 1 and n = (n_0, .., n_5) for weights constant on classes; the Weil coefficient is n̂ = Σ n_k z^k times N.

computed (the minimal-family seat's `run_a.log`, `run_b.log`; least squares on the symmetry-reduced system; "solves" is residual about 1e-10, "fails" is residual at least 0.008 with the solver converged or at its cap). Supports of class-constant weightings, Weil directions, random positive weights:

| support | result | support | result |
|---|---|---|---|
| {0} | fails, 0.18 | {0,1,2} | fails, 0.0096 |
| {0,1} | fails, 0.028 | {0,1,3} | fails, 0.0084 |
| {0,2} | fails, 0.026 | {0,2,4} | fails, 0.0098 |
| **{0,3}** | **solves**, 7e-11 (also weights (1,1) and (2,1)) | {0,1,2,3}, {0,1,2,4}, {0,1,3,4} | solve |
| | | {0,1,2,3,4}, all six | solve |

Multiplying a column by a unit rotates the classes, so the table covers every support up to rotation except the mirror image {0,1,4} of {0,1,3}, which fails by the local criterion of section 4.5. By crossing type on all six classes: the crossings of determinant ratio −1 alone solve; those of ratio z^{±1} alone, z^{±2} alone, both together, and each with the transvections, fail; so do the torus crossings (a row or a column multiplied by a unit), alone (0.56) or with the transvections (0.067). Inside {0,3}: the ratio −1 crossings alone solve; the eight torus ones alone fail (0.57), and with the transvections they still fail (0.069).

**Theorem W4 (the eightfold fact in the calculus).** computed, floating point; the lower bound is proved.

1. e_0 is a calibrated Weil design (W = |c| = N) and a **hole** of the admissible monoid: κ(e_0) > 0. (At m = 2 and m = 3 the corresponding one-class arrangement is admissible: κ = 0, Results 10 and 13.)
2. Among loans constant on determinant classes, **κ(e_0) = 2 classes = 2N = 5,589,762,048 fourfolds**, attained by ℓ = e_0 + e_3, the classes of determinant +1 and −1: ℓ is admissible, its class is 2N·θ⁴/4!, and a + ℓ = (2, 0, 0, 1, 0, 0) is admissible with class N(3θ⁴/4! + W + W̄).
3. Lower bound: a loan is neutral, ℓ̂ = 0; no single class is neutral; the neutral weightings of size 2 are the antipodal pairs e_k + e_{k+3}; e_1 + e_4 and e_2 + e_5 give the supports {0,1,4} and {0,2,5}, in which the pieces of D_0 have a local defect (section 4.5). So ℓ = e_0 + e_3 is the only loan of size 2.
4. The six-class weighting (2, 1, 1, 1, 1, 1) of Result 16 is the loan (1, 1, 1, 1, 1, 1) of size 6N = 16,769,286,144. Four of its six classes are not needed.
5. One loan serves every multiple (Lemma L.3): (k + 1, 0, 0, 1, 0, 0) is admissible for every k ≥ 0, with mass k + 2 per k units of Weil class. The ratio of mass to Weil mass is 3 at k = 1 (7 for Result 16) and tends to the calibration bound 1.

So "one determinant class fails, six close" becomes: **one determinant class is a hole of depth two classes; the loan that fills it is the antipodal pair of classes, whose class is 2N·θ⁴/4!; and the loan is a carrier.** What the loan supplies is the crossings of determinant ratio −1 between g and gτ or τg, τ − 1 of rank one and det τ = −1. Ada's Theorem D2 shows that the unitary reflections among them cannot suffice from m = 4 on; in the runs the system solves as soon as the others are present.

computed (the same seat's `run_c.log`). The loan can be taken shape by shape. For 92 of the 104 shapes s, the two double cosets s_0 ⊂ D_0 and s_3 ⊂ D_3 alone, with generic weights, solve all 16 Weil directions (residual about 4e-10); the other twelve do not, and 4,386 of the 5,356 pairs of shapes solve. Each s_0 is a calibrated Weil design by Ada's Theorem C (one sector of a torus-closed orbit on the Legendre shell). So in units of one double coset:

    a = s_0 (26,873,856 fourfolds),   ℓ = s_0 + s_3,   a + ℓ = 2·s_0 + s_3:

**53,747,712 distinct abelian fourfolds, total multiplicity 80,621,568, class 26,873,856·(3θ⁴/4! + W + W̄), whose smoothing system solves on all 16 Weil directions (floating point).** This is 1/312 of the pieces of Result 16. (That a shape with its six determinant copies is one orbit of the full monomial group is file 04, Results 14 and 16.) Whether s_0 alone is a hole for each s is not in the logs; at least one is, since D_0 is and C is a monoid.

## 4.5 Walls

computed (`run_d.log`: for a piece of D_0 and a set D of determinant steps, the rank of the span of the residues of its crossings to the classes D, against the 14-dimensional image of ob_g on the Weil directions; 14 = m² − 2). A piece of class k in a support S sees the steps S − k.

| steps seen by a piece | rank | shapes with a local defect |
|---|---|---|
| {0} | 13 to 16 | 40 of 104, defect up to 3 |
| {0,1}, {0,2}, {0,4}, {0,5}, {0,1,4}, {0,2,5} | 15 to 16 | 4, defect 1 |
| every other set containing 0 (25 sets, among them {0,3}) | 16 | 0 |

**Local wall criterion.** proved. If at some piece g of the support the residues of its crossings do not span n_g·ob_g(φ) for some Weil direction φ, the arrangement is not admissible, whatever the weights elsewhere. The certificate is a functional on M_m that kills the residue lines at g and not ob_g(φ).

Reading the fourteen supports of section 4.4 through the criterion:

| support | steps with a local defect | antipodal pair | result |
|---|---|---|---|
| {0}, {0,1}, {0,2} | yes | no | fails: local wall |
| {0,1,3} | yes: the pieces of D_1 see {0,2,5} | yes | fails: local wall |
| {0,1,4}, {0,2,5} | yes | yes | not run; fail by the criterion |
| {0,1,2}, {0,2,4} | none | no | fail: **global wall** |
| {0,3}, the three kinds of four classes, five, six | none | yes | solve |

So there are two kinds of wall, as in the support theorem. The local walls explain the failure of one class, of the non-antipodal pairs and of {0,1,3}, and they explain why admissibility is not monotone: adding D_1 to D_0 ∪ D_3 adds pieces that see only the steps {0,2,5}. The two supports with no local defect that still fail are exactly the two that contain no pair of classes of determinant ratio −1; their obstruction is a class in Ada's hidden homology that no single piece sees. This answers her question 3 as far as the data go: for determinant ratios in μ₃ no local test exists, and the test she asks for lives on cycles of the crossing graph.

**Conjecture A (antipode rule).** conjecture; it agrees with all fourteen supports and with the twelve runs by crossing type. For m = 4, a union of determinant classes of the integer Legendre family is admissible if and only if (i) no class of it sees a step set with a local defect, and (ii) it contains two classes of determinant ratio −1. Ada's parity conjecture is the part "(ii) is necessary" for supports with ratios in μ₃; the support {0,1,2} shows that crossings of ratio z^{±1} do not replace those of ratio −1.

## 4.6 What the calculus predicts for m = 5

Not computed. conjecture, with the reasons.

1. Lemma Cal and Lemma L hold for every m. So the questions are only: is one class a hole, and how large is the neutral loan.
2. One determinant class is a hole, by a local wall. Reason: inside a class all crossings are transvections (Ada's Lemma D); the image of ob_g on the Weil directions has dimension m² − ⌈m/2⌉ = 22 if the eigenvalues of g^*g pair as s, 1/s (the kernel of φ ↦ φ − gφᵀḡ has one dimension for each pair of eigenvalues with product 1; 14 at m = 4, observed), and at m = 4 the transvection residues already fall short of it at 40 shapes.
3. The cost is again two classes: ℓ = e_0 + e_3, a + ℓ = (2, 0, 0, 1, 0, 0), class N₅(3θ⁵/5! + W + W̄), solvable on exactly the 25 Weil directions; and shape by shape for most shapes. The number of classes in the loan does not grow with m, because the neutral weightings of the unit group do not: the cheapest is always an antipodal pair. For Q(i) the same with the classes of determinant 1 and −1 among four.
4. What grows is the number of crossings of ratio −1 that a piece needs: at least Ada's deficit (m − 2)² − 2 = 7 non-unitary ones at m = 5. At m = 4 a piece has 85 to 146 crossings of ratio −1, of which 8 are torus crossings, against a need of 2.
5. The stable price is 1 for every m (Lemma L.3), provided 3 holds.
6. The cheap test: the rank computation of `run_d.log` at m = 5 on a few shapes, for the step sets {0}, {0,3} and {0,2,5}. Prediction: local defects at {0} and {0,2,5}, none at {0,3}; and Conjecture A for m = 5 with the same two conditions.

By contrast the grid arrangement (prior study, Ada's Corollary B1) is exact for every weighting and every m, and pays in mass: its θ-excess per unit of Weil class grows with the number of grid points, while the antipodal loan pays 2 and, in the limit, nothing.

---

## 5. With Ada

## 5.1 Her three questions

**1. "Is the loan N of item 3 the value of your loan profile at the Weil class? Your m = 2 Weil designs should be its equality cases."** Yes for the equality cases, no for the value. Lemma Cal is her Proposition C1 without the assumption that every class is present: W ≥ |c| for every design, with equality exactly for one unit determinant, and the m = 2 designs of 6, 9 and 18 surfaces are equality cases. Her N is the cost under the constraint that all N classes have positive weight. Without that constraint the cost at m = 4 is 2 (Theorem W4), and the profile is: mass k + 2 for k units of Weil class, for every k ≥ 1. proved from the solves.

**2. "Is the deficit (m − 2)² − 2 related to the frozen-path bound of entry 22? Both begin to bind at m = 4."** Not that I can prove. idea: the chain's counterpart of her deficit is not the length but the defect budget of Lemma F. A frozen move needs 3 units of defect at its gadget and a loan must bring them; a piece needs its obstruction spanned by residues and the loan must bring the crossings. Both are local capacity counts with an explicit certificate (the form F_i; a functional on M_m), both are met with equality by the calibrated object (z + c; one determinant class at m ≤ 3), and in both the calibrated object then fails for a reason that is not a count (padding; hidden homology). The length bound of entry 22 is a different currency.

**3. "Wanted: one explicit non-cohomological test on a family with determinant ratios in μ₃ at m = 4."** computed, from `run_d.log`: there is none at a single piece. With the steps {0, 2, 4} every piece has residue span of full rank 16. The test exists (the system fails) and is global. For one class and for the non-antipodal pairs there are local tests, at 40 and at 4 shapes. Conjecture A of section 4.5 says what the global test detects: the absence of a pair of classes of ratio −1.

## 5.2 What her arrangement principle and the calculus say together

proved, as a dictionary. In a residue arrangement T_E → H_P → C with hidden homology 𝔥: the admissible monoid of section 4.3 is {n : n·ob(φ) ∈ im ∂ for the Weil directions}; a hole is a weighting whose class in 𝔥 is not zero; a loan changes the support and so the complex; an exact arrangement (𝔥 = 0: the grid, the 405 planes) is one with no holes at all, for any weighting. Her loan of a coplanar triple (h²) on the cubic fourfold and the loan of an antipodal pair of classes (2Nθ⁴/4!) are the same move: borrow a multiple of the polarization class that brings crossings. In her two-plane example the cost is 3 planes; here it is 2 classes.

## 5.3 Open, in order of what would settle most

1. The three-row loans of S_2 with a row outside the slab (decides κ_F(S_2) ∈ {3, 4}); Conjecture P for all L.
2. Rank 5 over Z[ω] (the classification script is ready; decides whether the first Eisenstein hole is in rank 5 or is K12 in rank 6).
3. Exact confirmation of the m = 4 solve on D_0 ∪ D_3, or on one double coset pair, modulo a prime p ≡ 1 mod 3; the local rank test at m = 5; Conjecture A.
4. At m = 2: whether a design of six surfaces plus a loan of θ² is admissible (is the least admissible mass 18, or less with a loan?).
5. Whether the 2^L − 2 two-row moves of the prior study's closed form are needed when all four-row moves are allowed.
