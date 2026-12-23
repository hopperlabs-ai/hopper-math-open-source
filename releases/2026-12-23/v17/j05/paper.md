> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#j05).

# Triangle tensor powers and the Eisenstein plane lattice

The triangle tensor calculation constrains support. The Eisenstein lattice calculation constrains the integral vectors available on that support. Two equal rational spans can have different indices, as for 2ℤ inside ℤ. Comparing a sharp example with X22 requires a common lattice, the same positivity convention and the same rule for counting repeated pieces. A matching rational direction alone is insufficient. We retain the two arguments as Part I and Part II, each with its own numbering. The labels Theorem C and Theorem D occur in both parts, and each refers to the part in which it stands unless the other part is named. This comparison is the proposed common statement. Any stronger identification in either part remains subject to review.

# Part I

## The hub law on a tensor power of a triangle

 Each statement is tagged: proved, computed, conjecture, idea, fixed.

The vocabulary is that of J03, Part I, and J04, Part I: pieces, crossings, T\_E → H\_P → C, hidden homology 𝔥, hubs, middles, currents. Part II works in the plane lattice Z[ω] of classes; this part is about the object that carries those classes, the object F\_d of Result 31, and what it is as an arrangement.

Sources that are not published. Several statements of this part are given with a short proof or with none. The proofs and tables are in three working notes of this project, one for sections 1 to 4, one for section 5 and one for section 7; where a statement is tagged proved and no proof follows, the proof is there. Results 29 to 32 are numbered statements of a further note of this project. Result 29 is the comb cycle in closed form for every m: a sum of pieces labelled by words, in which a piece with j pairs of letters (S, 0) has weight 3\^{j−1} for j ≥ 1. Result 30 writes the Weil class as a character sum of the three thirds of a complete intersection, each third a union of 3\^{m−1} pieces. Result 31 is the dictionary at the split point X = E\^m: the object F\_d on E\^m is the sum, over the words with product d, of the tensor products of the three objects of the exact triangle O(−0) → O → O\_0 on E; its class lies in the plane spanned by exp(ωΘ) and exp(ω̄Θ); and a pair of such objects goes to an object on X × X̂ by Orlov's equivalence. Result 32 names simple objects that carry the smallest classes of that plane; they are sheaves on the theta divisor. None of these notes is published; what is used of them is stated where it is used.

Programs. The program `first_order.py`, with its module `helix.py`, builds the Ext algebra of the cut power of the elliptic triangle (c = 3) for m = 2, 3, 4. It checks associativity of the product on 20,000 random triples of basis elements for each m, of which 2557, 509 and 97 have a non-zero product, with no failure. It checks that the three loop modes are central, to 10⁻¹⁵ in floating point. It computes the numbers T\_E and H\_P and the rank, kernel and cokernel of the residue map of Theorem G, with ranks taken in floating point. For the pair of letters (0, 1), and for the pair (0, 2) when m ≥ 3, it finds which of the four products of the modes u and ū lift to first order. It prints the dimension of 𝔥 from the formula of Theorem H and does not compute it. The saved output is `first_order.out`. These three files are published beside this paper, in the folder files. The other programs of this part, for Theorem E and for the quadratic level in section 4, are not published.

## 0. What is new, in one page

1. **The tensor power of a triangle is counted by a box.** A triangle has a helix P\_i (P\_{i+3} = P\_i[1]) with one-dimensional Homs exactly for steps 0..c. For the cut m-th power, Ext\^n at a piece is the number of δ ∈ {0..c}\^m with Σδ = 3n. The elliptic triangle has c = 3, the free triangle c = 1. proved
2. **fixed: Result 31's Ext table.** At m = 4 the groups are 27·(1, 20, 44, 20, 1), not 27·(5, 20, 36, 20, 5); the pieces are orthogonal and there is no negative Ext. Euler characteristic and class are unchanged.
3. **The arrangement is the root lattice A\_{m−1} modulo 3.** Pieces are points, crossings are roots, hubs are K\_{2,2} with a diagonal (two middles) and octahedra (four middles). It is hub-complete, but only together with the loops: the two-middle law is h + h̄ = a + b + t·(Δx)², with a displacement term. proved, computed
4. **First order is settled for every m.** The residue map is the boundary map of C(m,2)·3\^{m−2} three-cycles; rank m(m−1)3\^{m−2}; the liftable directions are exactly the Weil directions; 𝔥 has dimension C(m,2)(3\^{m−2} − 2\^{m−2}) and no obstruction lands in it. proved, computed for m ≤ 4
5. **What the Massey product contributes.** Four things: the relation c\_0 − c\_1 + c\_2 = 0 on directions (it cuts three loop modes per letter to two); all of the hidden homology (the third mode in the spectator letters); the b b b part of Ext², reachable only by Massey words; and on the Fermat side, for the residue-field object taken together with its grade twists, it is the cubic equation itself (Dyckerhoff). proved
6. **The general statement holds for m = 2, 3 and fails for m = 4 in a precise way.** At the quadratic level every class-keeping direction is solvable for m = 2 and m = 3. At m = 4 the solvable set is, on the evidence, a proper subvariety; on the slice of polarised deformations a free period is drawn to the tangent cone of the Jacobian locus at E⁴, 1/√M\_1 ± 1/√M\_2 ± 1/√M\_3 = 0, in three of four seeds, with solutions only at infinity. computed
7. **The Fermat cubic is the sixth cut power of the free triangle.** HMF\^Z(x³) is the universal triangle; HMF\^Z(Σx\_l³) is its cut power, after idempotent completion; the word is the residue-field factorisation with Ext (1, 20, 1); the thirds are words in a second alphabet, the three point objects of x³ + y³, whose classes add to zero in Z[ω]. The equivalences of categories are known theorems, credited in section 5; the counts and classes are proved here.

## 1. The box

Let T be a triangle with helix P\_i, rotation Φ (Φ(P\_i) = P\_{i+1}, Φ³ = [1]) and Hom⁰(P\_i, P\_{i+s}) = C exactly for 0 ≤ s ≤ c. For the triangle O(−0) → O → O\_0 on an elliptic curve, P\_0 = O, P\_1 = O\_0, P\_2 = O(−0)[1], c = 3, with generators a (step 1), b (step 2), ε = ab = ba, and aa = bb = 0, m\_3(a, a, a) = 1. The group K\_0 = A\_{m−1}/3A\_{m−1} acts on T\^{⊗m} by Φ\_jΦ\_l\^{−1}; F\_d is the sum of the orbit of words with label sum d.

**The rotation on an elliptic curve.** proved. Let T\_O be the spherical twist around O (Seidel and Thomas, arXiv math/0001043). The functor Φ\_E = T\_O ∘ (− ⊗ O(0)) moves P\_0 → P\_1 → P\_2 → P\_0[1], but its cube is (−1)\^\*[1] and not [1]. For a point x ≠ 0 it moves O\_x → O(−x)[1] → O(0 − x)[1] → O\_{−x}[1], so three steps carry O\_x to O\_{−x}[1]. In general Φ\_E³ ≅ (−1)\^\*[1] follows from the braid relation of the two twists and Mukai's theorem on the square of the Fourier transform (Nagoya Math. J. 81, 1981, Theorem 2.2). So the rotation used here is

    Φ = (−1)^* ∘ T_O ∘ (− ⊗ O(0)).

It agrees with Φ\_E on the three objects, because (−1)\^\* fixes O and O\_0; it commutes with both twists, and Φ³ ≅ [1]. With Φ\_E in its place Φ\_jΦ\_l\^{−1} would have order six. The tables below use only the objects P\_i and the maps between them, so they do not depend on this choice.

**Theorem A.** proved. Ext\^n(P\_k, P\_{k+δ}) has one basis vector for each δ ∈ {0..c}\^m with Σδ = 3n. Per piece: 1, 4, 1 (m = 2); 1, 10, 10, 1 (m = 3); 1, 20, 44, 20, 1 (m = 4) for c = 3, and 1, 20, 1 (m = 6) for c = 1. χ per piece is (1/3)Σ\_{ζ³=−1}((1 − ζ\^{c+1})/(1 − ζ))\^m.

**Theorem B.** proved; associativity computed for m ≤ 4. Ext\^•(F\_d, F\_d) = (Λ(a\_l) ⊗ C[b\_l]/(b\_l²))\^{step sum ≡ 0 mod 3} ⋊ K\_0\^∨.

**Link to the plane lattice of Part II.** proved. By Lemma X of Part II, χ(F, F) = (−1)\^{m/2}3\^{m/2−1}·2N(α) for even m; Theorem A gives χ(F\_d, F\_d) = 3\^{m−1}·2·3\^{m/2−1}cos(mπ/2). So the class of F\_d has norm 3\^{m−1}, and since 3 is ramified in Z[ω] it is (√−3)\^{m−1} times a unit: the norm-three class at m = 2, three times the norm-three class at m = 4. On the Fermat side the class of the word is √−3·unit at m = 3 and 3·unit at m = 6. **The words of a triangle have classes that are powers of √−3.**

## 2. The arrangement and its hub laws

**Theorem C.** proved. Two pieces cross when they differ by a root ρ\_{lj} = e\_j − e\_l. The crossings labelled {l, j} form 3\^{m−2} three-cycles. Chains of two crossings have two middles (returning, or passing to a root neighbour through a third letter) or four middles (four distinct letters; the six pieces form an octahedron). Every middle is present.

**Theorem D (hub laws).** proved. With crossing operators C\_{lj} and loop functions X\_p, the gluing equation is

    [C_{lj}, C_{jl}] = −κ_{lj},     [C_{lp}, C_{pj}] = [C_{lj}, X_p],     [C_{lj}, C_{pq}] = [C_{lq}, C_{pj}].

The first is Kirchhoff's law on the three-cycles; the second is the equal-current law at K\_{2,2} of J04, Part I, section 4, corrected by the displacement of the third letter; the third is the octahedron law and exists only for m ≥ 4.

**Theorem E.** computed (m = 3; the program is not published). With loops the system for a general Weil direction is solved to 10⁻¹⁴; without loops it has no solution. The second ends of a two-middle hub cross each other, and that diagonal crossing carries the difference of the displacements.

## 3. First order for every m, and the Massey product

Each letter has three loop modes on the helix: u = ζ̄\^i, ū = ζ\^i (ζ = e\^{iπ/3}) and c = (−1)\^i.

**Theorem F.** proved, computed. All three modes are central for the product; only u and ū are Hochschild classes, because the cocycle condition fails by (λ\_0 − λ\_1 + λ\_2)·b, the Massey product. u = α + ζ̄v, ū = α + ζv in terms of the classes of H¹(O) and H⁰(T).

**Theorem G.** proved, computed for m = 2, 3, 4. T\_E = H\_P = 3\^{m−1}m(m−1)/2, rank ∂ = m(m−1)3\^{m−2}, ker ∂ = coker ∂ = C(m,2)3\^{m−2}. A direction lifts to first order iff its charge sums to zero on every three-cycle; in W\_l ⊗ W\_j these are u\_lū\_j and ū\_lu\_j for m ≥ 3 (three of four dimensions for m = 2). These are the class-keeping directions.

**Theorem H.** proved, computed. 𝔥 = ⊕\_{l<j} Ann(W\^{⊗(m−2)}), of dimension C(m,2)(3\^{m−2} − 2\^{m−2}) = 0, 3, 30, 190. It consists of the charges that contain the mode c in a spectator letter. With a formal triangle 𝔥 = 0. No obstruction of a direction lands in 𝔥, so first order is exact on directions although 𝔥 ≠ 0: the right condition in the principle is 𝔥 ∩ (obstructions) = 0.

So the answer to "what does the Massey product of the triangle contribute": it is invisible in the product, it is the whole difference between the three central modes and the two classes, it accounts for the whole hidden homology, and its words are the only ones that reach the b b b part of Ext² (m ≥ 4).

**Proposition H′ (triple products fill 𝔥).** proved in the strict model in which one factor is A ⊗ C[b]/(b²), with A generated by a and h, ah + ha = 1, h² = 0, dh = a². Let m ≥ 3, fix a pair {l, p} and a third letter j, and let X\_1, X\_2, X\_3 be classes of Ext¹ of types b\_l a\_j, b\_p a\_j and a\_l a\_j a\_p, with coefficients χ\^(1), χ\^(2), χ\^(3) that are characters of the piece k, in the presentation of Theorem B. Put χ = χ\^(1) + χ\^(2) + χ\^(3) and suppose χ\_l = χ\_p, so that χ is a charge in coker ∂ for the pair {l, p}. Then the sum of m\_3(X\_1, X\_2, X\_3) over the six orders is zero unless χ\_j = χ\_l. When χ\_j = χ\_l it is a multiple of χ·ε\_lε\_p, and for χ\^(1) = χ\^(2) = 0 the multiple is ±6. As j runs over the other m − 2 letters these sums span exactly the part of 𝔥 that belongs to {l, p}, of dimension 3\^{m−2} − 2\^{m−2}.

*Proof.* With constant coefficients the product is computed from a\_j² = dh\_j and ah + ha = 1, and all six orders give the same value ±a\_la\_pb\_lb\_p. With coefficients, an order multiplies this value by the product of the characters read along a closed path of three steps, w\_1 = e\_j − e\_l, w\_2 = e\_j − e\_p, w\_3 = e\_l + e\_j + e\_p, whose sum is 3e\_j ≡ 0. Moving the first step to the end changes the product by the factor ω\^{−χ(w)}, w the step moved. Because χ\_l = χ\_p, each χ(w\_i) is ≡ χ\_j − χ\_l modulo 3, so the three cyclic orders add up to a multiple of 1 + ω\^{−(χ\_j − χ\_l)} + ω\^{−2(χ\_j − χ\_l)}, which is zero unless χ\_j = χ\_l. The characters with χ\_l = χ\_p = χ\_j for at least one j are the charges that contain the mode c in a spectator letter (Theorem H). ∎

The sum over the orders is needed: a single ordered product has in general a component outside 𝔥. It is this sum that enters the gluing equation, through m\_3(e, e, e). The statement concerns the bookkeeping of the obstruction spaces; it does not solve the equations of section 4.

## 4. The general statement

Aim: an arrangement that is a cut tensor power of an exact triangle deforms along exactly the directions that keep its class.

- First order: true for every m. proved (Theorem G).
- Quadratic level, m = 2: true; solved, rank 2, cokernel 1. computed
- Quadratic level, m = 3: true; a random combination of all six off-diagonal Weil directions is solved to 10⁻¹⁴, rank 62 of 90. computed
- Quadratic level, m = 4: false for the bare F\_d. Solved: one direction; the block on three letters; two disjoint pairs; a directed 4-cycle with free coefficients (3 of 3 trials). Not solved: the star, all twelve at random, the antisymmetric slice; on the antisymmetric and general slices the residual sits on a plateau (0.2 to 0.4, constant to five digits while the norm grows), also with rank-two gluings on two copies. dim Ext¹ = 540 < 594 = ½ dim Ext², a count that points the same way and proves nothing. computed, not proved

The programs for the quadratic level, in this list and in the rest of this section, are not published. They solve the equation e·e = −κ by the Levenberg–Marquardt iteration in floating point, from random starting points.

**The symmetric slice.** proved: u\_lū\_j + u\_jū\_l = i√3(α\_lv\_j + α\_jv\_l), so the symmetric Weil directions are the polarised deformations of E\^m and the coefficients τ\_{lj} are the off-diagonal periods. proved: the periods of four elliptic tails on a rational spine satisfy

    𝒮(τ) = (M_1M_2 + M_2M_3 + M_3M_1)² − 4M_1M_2M_3(M_1 + M_2 + M_3) = 0,    M_1 = τ_01τ_23, M_2 = τ_02τ_13, M_3 = τ_03τ_12,

the tangent cone of the Jacobian locus at E⁴. computed: with five τ pinned at random and the sixth free, the solver runs to infinity with the residual falling like 1/|e| and the free period tends to a root of 𝒮 in three of four seeds (distances 7.0·10⁻⁵, 1.1·10⁻³, 5.5·10⁻³ and still decreasing; the fourth seed stalled far away with a residual twenty times larger). With all six periods pinned the residual falls faster on the cone than off it (exponents 1/2 and 0.1 in the norm at 1200 steps), but a long run off the cone (8804 steps) is still falling, so it is not shown that the residual stays away from zero off the cone. What is established is that the free period is drawn to the cone; whether the cone is the whole solvable set on this slice (H1) or the locus where the expansion at infinity degenerates (H2) is open.

**Reading.** idea. The supports of the pieces are the coordinate subtori of E\^m, the degenerations of the Brill–Noether loci W\_s; the crossings glue them into connected unions; for s = 1 this is the m axes glued at the origin, a curve of minimal class, which by Matsusaka and Ran exists only on Jacobians. For m ≤ 3 every indecomposable principally polarised abelian variety is a Jacobian. So F\_d is the object "glued from the W\_s", and under H1 it follows E\^m into the Jacobian locus. The solutions sit at infinity in the quadratic truncation because on the cone the leading part of the gluing squares to zero and the Massey products enter at the order of κ.

**Conjecture I (the integral form of the statement).** conjecture. A cut tensor power of a triangle deforms along exactly the directions along which its class stays in the image of K\_0, not merely of type (p, p). At m = 4 the class 3v′ is integral and Hodge on every principally polarised fourfold but is not in the lattice of line bundles and points, and on the polarised slice the locus is the Jacobian locus. Classes with even coordinates (such as the class 2v of Part II) should deform everywhere; a rank-two gluing on F\_d ⊕ F\_d was tried and did not solve in 1500 seconds on the symmetric slice (6.8·10⁻², still falling), so this is untested, neither confirmed nor refuted.

## 5. The free triangle and the Fermat cubic

**Theorem J.** The equivalences are known; the count and the class are proved. Let f\_m = x\_1³ + … + x\_m³, let HMF\^Z be the category of graded matrix factorisations with deg x\_l = 1, and let L\_m ≅ Z ⊕ (Z/3)\^{m−1} be the maximal grading group of f\_m, with K\_0 the kernel of L\_m → Z.

1. Tri = HMF\^Z(x³) = D\^b(A\_2) is the universal exact triangle, of box 1 (Takahashi, arXiv math/0506347, Theorem 3.1; Orlov, arXiv math/0503632, Corollary 2.9). Its rotation is the grade shift Φ = (−1)[1], and Φ³ = [1].
2. HMF\^{L\_m}(f\_m) = Tri\^{⊗m} (Futaki and Ueda, arXiv 0912.0316, Theorem 1.2). The category with the ordinary grading is the K\_0-equivariant category of Tri\^{⊗m}, which is the idempotent completion of the dg orbit category: HMF\^Z(f\_m) = (Tri\^{⊗m})\^{K\_0} = (Tri\^{⊗m}/K\_0)\^♮ (Elagin, arXiv 1403.7027, Theorems 4.2 and 6.9). The completion is necessary. The orbit category without it lacks the three point objects for m = 2, the skyscraper sheaves for m = 3 and the 27 planes of a pairing for m = 6.
3. HMF\^Z(f\_3) is D\^b of the Fermat elliptic curve, and HMF\^Z(f\_6) is the K3 category of the Fermat cubic fourfold (Orlov, Theorem 3.11; Kuznetsov, arXiv 0808.3351).
4. The image of a word is, up to shift and grade twist, the residue-field factorisation k\^stab. Its groups Ext\^n = Λ\^{3n}(C\^m) are the box count of Theorem A with c = 1, (1, 20, 1) at m = 6, and there its class is 3·root in A\_2.

**The cubic as a triple product.** The classes a\_l lie in Λ¹(C\^m). They are not endomorphisms of k\^stab in HMF\^Z(f\_m), whose graded endomorphisms are only the Λ\^{3n}. They are maps between the three objects k\^stab, k\^stab(−1)[1], k\^stab(1), and between these one has m\_3(a\_l, a\_l, a\_l) = ±1, the Massey product of the l-th triangle. On one object the same formula holds only after the grading is reduced to Z/2. There it is a known theorem that the minimal A\_∞ structure on Λ\^•(C\^m) recovers the cubic (Dyckerhoff, arXiv 0904.4713, Theorems 5.8 and 5.9).

**Proposition J′ (the single graded object).** proved. Let m\_n be the products of a minimal model of the graded endomorphisms of k\^stab in HMF\^Z(f\_m), strictly unital and equivariant for the diagonal group μ\_3\^m.

- For m ≤ 5, m\_n = 0 for all n ≥ 3.
- For m = 6, m\_3 = 0.
- For m ≥ 7 there is a non-zero triple product: ⟨a\_{012}, a\_{034}, a\_{056}⟩ contains ±a\_{123456} and does not contain 0, where the letters are numbered 0, …, m − 1 and a\_S is the product of the a\_l with l in S.

*Proof.* For m ≤ 5 the cohomology is in degrees 0 and 1; n inputs of degree 1 give an output of degree 2, which vanishes. For m = 6 the only possible output of m\_3 is on Λ³ × Λ³ × Λ³ with value in Λ⁶. Let c\_l be the number of the three inputs that contain the letter l. Equivariance requires c\_l ≡ 1 mod 3 for each of the six letters, and 0 ≤ c\_l ≤ 3, so c\_l = 1 and Σc\_l = 6; but Σc\_l = 9. For m ≥ 7 use the strict model of Proposition H′ without the b. The products of the first two and of the last two classes vanish in cohomology because the letter 0 is repeated, a\_0² = dh\_0, and a\_0h\_0 + h\_0a\_0 = 1 gives the value ±a\_{123456}. The indeterminacy lies in a\_{012}∧Λ³ + Λ³∧a\_{056}, whose elements all contain the letter 0. ∎

So on the cubic fourfold the product m\_3 of the single object is zero, and the cubic equation is seen only on the object together with its twists. Higher products at m = 6 are not decided here.

**Theorem K.** The equivalence is known; the statements on classes and planes are proved. HMF\^Z(x³ + y³) = D\^b(D\_4) (Orlov, Theorem 3.11 (ii), applied to the three points x³ + y³ = 0 of P¹) has three point objects p\_0, p\_1, p\_2, permuted by the symmetry. They are mutually orthogonal: Ext\^n(p\_i, p\_j) = 0 for i ≠ j and all n, since they come from three different points. Non-zero maps between different p\_i appear only after a grade twist. Their classes satisfy [p\_0] + [p\_1] + [p\_2] = [C] + [τC], which is zero in the twist-coinvariant lattice Z[ω]. The 27 planes of a pairing are, after projection to the K3 category, the words p\_{w\_1} ⊠ p\_{w\_2} ⊠ p\_{w\_3}, the thirds Y\_d are the sums of words with label sum d, and the eigenclasses of J04, Part I, section 6, are tensor products of the letter characters. The cone {x\_l³ + y\_l³ = 0} of 3\^m linear spaces is both the tangent cone of the comb and (m = 3) the 27 planes.

The abelian and the Fermat side share the count of Theorem A, the form of the class and the character-sum loan, with (box, length, alphabet level) equal to (3, m, 1) on E\^m and (1, 6, 2) on the cubic fourfold. This is a comparison of numbers and classes. It is not one theorem about the cubic fourfold and the abelian fourfold: the two have six and four factors, groups (Z/3)⁵ and (Z/3)³, and Calabi–Yau dimensions 2 and 4, and no functor between them is constructed here. The structure also sits in different places. On E\^m it is in crossings and loops, with the Massey product as a correction. On the Fermat side there are no crossings, and what the triangle adds to the product is the triple product between the twists. The point alphabet is a triangle on classes but not an exact one; the exact triangle is one level down.

## 6. For Part II

Theorem T of Part II turns the class part of the Reading of section 4 into a theorem, conditional on the theorem of Engel, de Gaay Fortman and Schreieder named in Part II (on the very general fourfold no object has a class outside 2·Z[ω], in particular not 3v′), so Conjecture I at m = 4 on the polarised slice reads: the gluing deforms exactly where θ\_3 is algebraic. Answers to questions 1 to 3 of Part II, section 4.2, follow; the proofs are in the unpublished note for section 5.

- proved. The identity Σ\_j Z\_j\^{(m−1)} q(ω\^{−j}γ) = m·sq(γ) is the Fourier inversion of the character-sum loan, with a loan that cancels only in the sum: one term is (m/3)·sq(γ) + (3\^{m−2}/(m−1)!)(ω\^jA + ω\^{−j}B), A = γ²t\^{m−1}x + γ̄²x\^{m−1}y + N(γ)y\^{m−1}t, B its conjugate partner.
- proved. No non-negative combination of the 27 planes of one pairing (the words of the cone 𝔏\_3) lies on the ray of sq(√−3) = −Z\_0 + 2Z\_1 + 2Z\_2: the unions of words fill exactly the closed comb triangle.
- proved. On the cubic fourfold instance the carried sublattice of the copy of Z[ω] is all of A\_2 on every cubic fourfold (Addington and Thomas, arXiv 1211.3758); the residue hole is a feature of the abelian side.

Questions for Part II.

1. Theorem D of Part II carries a pair of classes (v(α), v(β)) on X to the Weil coordinate ±ζ\_0αβ on A. By section 1 of this part the objects F\_d have α = (√−3)\^{m−1}·unit. Which (X, C) of the lattice L do the pairs (F\_d, F\_{d′}) give at m = 4, and is the condition "class in the lattice of line bundles and points" on X the same as a class of L being a sum of squares sq(γ) in Lemma Q of Part II?
2. The reflected class sq(√−3) of G39 is on the ray of the norm-three class that F\_d is a multiple of. At genus three everything is a Jacobian and the gluing solves in every direction (Section 4). Is the moment system E S = 0, E S² = 0, E|S|² = 3 of Part II, section 2.1, the genus-three shadow of the hub laws of Theorem D of this part? There is no derivation, only the question.
3. Section 4 predicts that at genus four the objects exist over the Jacobian locus only. Does the plane lattice see this, for example as a class that is a sum of images of products of symmetric powers of a curve (the monomials of Part II, section 2.1) but of nothing else?

## 7. Open items of J04

Of the items of J04, Part I, section 7, the injectivity statement for D\_3 and the rank for the failed m = 4 covers are not closed. F4, a conjecture when this part was written, is Theorem F4 there, proved for a curve of genus three that is not hyperelliptic. One reduction: injectivity of the semiregularity map is needed only on the span of obstruction classes, and the tensor power is an example where 𝔥 ≠ 0 and this weaker statement holds for every m. The two mechanisms of failure at m = 4 in our tables are different: deleted crossings give a first-order rank, the tensor power gives a second-order condition on the direction.

# Part II

## The Eisenstein plane lattice and its smallest objects

Every statement carries one tag: proved, computed, conjecture, idea, or fixed. A program or a saved output cited by file name is published beside this paper, in the folder files. Where a computed statement rests on a program that is not there, the text says so.

**Contents.** 1. One statement for both sides: the plane lattice on X is Z[ω], the plane lattice on X × X̂ is the lattice of integral binary quadratic forms, the dictionary of Result 31 is multiplication and, on the diagonal, the square map (Lemma X, Lemma Q, Theorem D, Theorem T); the carried ideal, which is (2) on the very general fourfold and fivefold and Z[ω] on Jacobians; rule R16 (residue holes); the list of holes for m = 2, 3, 4, 5; the comb in closed form on every X ⊗ O (Theorem C). 2. The genus-three image results in this language: the reflected class is sq(√−3); m·sq(γ) from C(m+1, 2) images on every ray and in every genus (Theorem M); the semigroup 3N on the rays congruent to the first comb or divisible by √−3 (Theorem R); what the bound of twenty is. 3. Further items: all 373,248 leaves of rank 5; the first Eisenstein hole of determinant 3 is E6 ⊗ O in rank 6 (Theorem H6); the start of rank 6; W = 18 narrowed (Lemma Rk, Lemma Sep, Propositions Pr and Gr). 4. Answers to Part I, questions for Part I, corrections, open list.

**Credits.** The dictionary at the split point, the objects F\_d and the table of smallest objects for m = 2, 3, 4 are Results 31 and 32 of the unpublished note described at the head of Part I. The class 2v, its fixed-point rule and the unit symmetry are from another unpublished note of this project, which proposes a rank-two sheaf on the theta divisor of a principally polarised abelian fourfold as a candidate object; it is called the Prym note below. The reflected class on the square of a genus-three Jacobian, its semigroup ⟨3, 10, 11⟩, the ten types of generators and the condition on the products of slopes are in G39, Part II. The four-image and five-image statements, the doubled squares, the exact lengths for small k and the bound of twenty are from an unpublished study of this project of reduced images on that square, which continues G39; it is called the image study below. The statement that every curve class on the very general principally polarised abelian variety of dimension at least 4 is an even multiple of the minimal class is Engel, de Gaay Fortman and Schreieder (arXiv 2507.15704, Theorem 1.1). We cite that theorem and have not checked its proof; every statement below about the very general principally polarised abelian variety, or the general Prym, of dimension 4 or 5 is conditional on it. The classification of unimodular Eisenstein lattices is Feit's (J. Algebra 52, 1978); the gluing examples are in Abdukhalikov and Scharlau (arXiv 0710.3664). The idea that the bare F\_d must fail at m = 4 for a reason of integral classes is also in Part I, section 4, independently; section 1 of this part proves the class statement.

## 1. The Eisenstein plane lattice, both sides in one statement

Notation. O = Z[ω], ω² + ω + 1 = 0, K = Q(ω), N(α) = αᾱ, Tr(α) = α + ᾱ. X is a principally polarised abelian variety of dimension m with polarisation Θ, θ\_k = Θ\^k/k!. A = X ⊗ O (as a variety X × X, and X × X̂ after the polarisation). D\_m = m!·3\^(m−1)·C(2m, m) = 36, 1080, 45360, 2449440 for m = 2, 3, 4, 5.

## 1.1 The two lattices

**The X side (Results 31 and 32).** P\_X(Z) is the lattice of integral classes v = Σ v\_k θ\_k with v\_(k+2) = −v\_k − v\_(k+1), the integral points of the plane spanned by exp(ωΘ) and exp(ω̄Θ).

**Lemma X.** proved. P\_X(Z) ≅ O by

    α ↦ v(α),   v_k = Tr(α ω^k / √−3).

For α = x + yω the first two coordinates are (c\_0, c\_1) = (y, x − y), and c\_0² + c\_0c\_1 + c\_1² = N(α). The Mukai pairing is

    m even:  χ(v(α), v(β)) = (−1)^(m/2) · 3^(m/2 − 1) · Tr(ᾱβ),          so χ(F, F) = −2N for m = 2 and 6N for m = 4;
    m odd:   χ(v(α), v(β)) = (−1)^((m+1)/2) · 3^((m−1)/2) · (2/√3) · Im(ᾱβ),   so χ(F, F) = 0 and χ takes the values ±3, ±9 on a basis for m = 3, 5.

The order-three autoequivalence of the triangle (Result 31, the element g of SL\_2(Z) on each factor, which exists on every X as a product of the twist by Θ and the Fourier transform) acts on P\_X(Z) as multiplication by ω\^m up to the shift, and the shift acts as −1. So for 3 ∤ m the unit group O\^× acts on P\_X(Z) through autoequivalences.

*Proof.* The recursion has characteristic roots ω, ω̄; the solution with v\_0 = y, v\_1 = x − y is Tr(αω\^k/√−3) because Tr(α/√−3) = y and Tr(αω/√−3) = x − y. The pairing: χ(exp(sΘ), exp(s'Θ)) = (s' − s)\^m, and v(α) = (α exp(ωΘ) − ᾱ exp(ω̄Θ))/√−3, so only the two cross terms survive, each with (ω̄ − ω)\^m = (−√−3)\^m. ∎

Here a = (1, 0, −1, 1, 0, …) is v(1 + ω) and b = (0, 1, −1, 0, 1, …) is v(1); both have norm one.

**The A side (Theorem L of J04, Part II).** L = {(X, C) ∈ Z × O : C ≡ X mod √−3}, the class of (X, C) being (X/3)·Θ'\^m/m! + (C/3)·W + (C̄/3)·W̄, with Θ' the polarisation of A and W the Weil class. The cone of classes that are non-negative on the calibrations is X ≥ |C|. The degree of (X, C) is X·D\_m. The three combs are (1, ζ), ζ³ = 1.

**Lemma Q (the square map).** proved; checked by the program `square_map_checks.py` for the linear forms px + qy with |p|, |q| ≤ 4 (item 1 of its saved output `square_map_checks.out`).

1. sq: O → L, γ ↦ (N(γ), γ²), is well defined, and sq(γ) lies on the boundary X = |C| of the cone.
2. The boundary classes of L are exactly the n·sq(γ) with n ≥ 0 and γ primitive; γ is determined up to sign. So **primitive boundary classes of L ↔ primitive elements of O up to ±1.**
3. L is the lattice of classically integral binary quadratic forms a x² + 2b xy + c y² under (a, b, c) ↦ (a − b + c, (a − c) + (2b − c)ω); the square of the linear form px + qy goes to sq(p + qω); the cone is the cone of positive semidefinite forms; the determinant of the form is (X² − N(C))/3, the calibration defect.
4. (Mordell 1930, a known fact, recalled and checked on the 773 forms with a, c ≤ 9, item 2 of the same output.) Every class in the cone is a sum of at most five classes sq(γ), and of at most four when it is on the boundary (Lagrange).

*Proof.* 1: γ² ≡ N(γ) mod √−3 because γ ≡ γ̄ mod √−3. 3: the displayed map is linear with determinant 3, the index of L in Z × O, and its image satisfies the congruence; a direct substitution gives the square. 2 follows from 3: the boundary is the set of forms of rank one, n·(px + qy)² with (p, q) primitive. ∎

Names for the first boundary classes (m = 4 degrees in brackets):

| γ | N(γ) | sq(γ) | what it is |
|---|---|---|---|
| unit | 1 | (1, ζ) | a comb [45,360] |
| √−3 | 3 | (3, −3) = −Z\_0 + 2Z\_1 + 2Z\_2 = 2Θ'\^m/m! − 3Z\_0 | the reflected class of G39, Part II; the first boundary class outside the comb triangle [136,080] |
| 2 | 4 | (4, 4) = 4·comb | the class 2v of the Prym note with itself [181,440] |
| 3 + 2ω | 7 | (7, 1 + 4√−3) | the hole candidate (7, 1 ± 4√−3) of J04, Part II, section 2.3 [317,520] |

## 1.2 The dictionary on classes

Result 31 gives the dictionary on objects at the split point X = E\^m: a pair (F\_1, F\_2) of objects on X goes to an object E(F\_1, F\_2) on X × X̂ = A, by Orlov's equivalence applied to F\_1 ⊠ F\_2\^∨. On classes it is the following.

**Theorem D (the dictionary on the two plane lattices).** proved (hand computation in the one-factor model of Result 31; checked against Result 31 at m = 2 and m = 4, see the checks below). Let F\_1, F\_2 have classes v(α), v(β) in P\_X(Z). Then ch(E(F\_1, F\_2)) lies in the span of the powers of Θ' and the two Weil classes, and

1. its **Weil coordinate** is C = (−1)\^(m−1)·ζ\_0·αβ, bilinear in (α, β), where ζ\_0 is one fixed cube root of unity (it depends only on m modulo 3 and on how X̂ is identified with X);
2. its remaining part is a function of the **secant coordinate** σ = ᾱβ alone and of the twist of E by a power of Θ': it is σ·(iε/√3)·exp(τΘ') plus the conjugate, with τ = ε(b + 1/2 − i/(2√3)), ε = ±1 the orientation and b ∈ Z the twist;
3. **rank E = ±χ(F\_2, F\_1)**;
4. the integral class c\_m(E) has Weil coordinate (m − 1)!·ζ\_0·αβ.

*Proof.* On one factor the three objects P\_1, P\_ω, P\_ω² have classes (1, 0), (0, −1), (−1, 1) in (rank, degree), which correspond to 1, ω, ω² in O. The class map M(z, z') = ch(E(P\_z, P\_z')) is bilinear over Z, so it extends to (O ⊗ C) × (O ⊗ C), and O ⊗ C = C e\_+ ⊕ C e\_− by the two embeddings. Result 31 gives the three diagonal values, M(z, z) = [c\_z] + (point part), the classes of the three curves of the comb, and says that a mixed pair goes to a line bundle ℓ on the factor. Solving: M(e\_+, e\_+) is one third of the factor Weil class w\_χ = Σ χ(z)[c\_z], and M(e\_+, e\_−) = (iε/√3)·exp(τΘ'), for the equivariant choice ℓ = ε(bΘ' + c\_ω²), with which all three point parts are ε(2b + 1). On E\^m the class exp(ωΘ) is the pure tensor of the vectors (1, ω), and (1, ω) = (1 − ω²)·e\_+ on each factor; so v(α) is a combination of the two pure tensors e\_+\^(⊗m) and e\_−\^(⊗m) with coefficients proportional to α and ᾱ. The class of E is therefore a sum of four pure tensors: M(e\_+, e\_+)\^(⊗m) and its conjugate, with coefficients αβ and ᾱβ̄ (the two Weil classes), and M(e\_+, e\_−)\^(⊗m) and its conjugate, with coefficients αβ̄ and ᾱβ (the exponentials). The constant in item 1 is (1 − ω²)\^(2m)/(−3·3\^m)·3 = (−1)\^(m−1)·ω\^(2m). Item 3 is the degree-zero part of item 2. Item 4: all ch\_k(E) with k < m are multiples of Θ'\^k, so c\_m and (−1)\^(m−1)(m − 1)!·ch\_m have the same Weil coordinate. The statement for an arbitrary ppav X follows because both sides are given by universal polynomials in the Künneth components of the polarisation. ∎

Checks. Result 31's object F\_d has α\_d = −ζ\_d(√−3)\^(m−1), of norm 3\^(m−1) (m = 2: 2 + ω = −ω√−3, class 1 + Θ − Θ²; m = 4: three times a class of norm 3, χ = 6·27 = 162, as in Result 32). The formula gives C(F\_d, F\_d') = ζ\_0ζ\_dζ\_d'·3\^(m−1): 3\^(m−1) combs, the count of Result 30. The rank of E(F\_d, F\_d) at m = 2 is −6 = χ(F\_d, F\_d).

fixed. The Prym note says, in the second of the steps that it lists as remaining for its candidate, that the rank of E vanishes for F\_1 = F\_2 and prescribes F\_2 = R(F). For even m the rank is χ(F\_2, F\_1) = (−1)\^(m/2)·3\^(m/2−1)·Tr(ᾱβ): on the diagonal it is 6N at m = 4, not zero, and with β = ωα it is −3N. It vanishes exactly when ᾱβ ∈ √−3·Q. For the class 2v of the Prym note (N = 4): rank 24 with itself and 12 in absolute value with R(F).

**Corollary D1 (cost is multiplicative; the diagonal is the square map).** proved.

- N(C(E)) = N(α)·N(β).
- For F\_1 = F\_2 = F of class α the Weil coordinate is ±ζ\_0·α², the Weil coordinate of sq(α) up to the unit rotation: **the diagonal pair (F, F) sits over the boundary ray of sq(α)**, and the calibrated class on that ray with the same Weil coordinate has X = N(α), degree N(α)·D\_m.
- Two norm-one classes give ± a comb. A class of norm one on X is therefore what a comb costs on the X side.

## 1.3 One statement

**Theorem T (the two-sided plane lattice).** proved, with the parts tagged computed where a computation is used. In (c) and (d) the entries for the very general variety and the general Prym in dimensions 4 and 5 are conditional on the theorem of Engel, de Gaay Fortman and Schreieder. The other statements of (c), that I\_X is O or (2) and, for m = 4, that it is O exactly when θ\_3 is algebraic, do not use it.

(a) The plane lattice on X is O (Lemma X); the plane lattice on A is the lattice of classically integral binary quadratic forms over O-coordinates (Lemma Q); the dictionary of Result 31 is, on Weil coordinates, the multiplication O × O → O, (α, β) ↦ ζ\_0αβ up to sign, and on the diagonal it is the square map O → ∂(cone of L) (Theorem D).

(b) Cost. On X an object of class α costs N(α): χ(F, F) = 6N(α) at m = 4. On A a calibrated effective cycle of class sq(γ) costs N(γ) combs: degree N(γ)·D\_m. The two costs correspond: norm ↔ norm.

(c) The carried ideal. Put I\_X = ch(K\_0(X)) ∩ P\_X(Z), the classes of the plane carried by objects. For 3 ∤ m it is an ideal of O (it is stable under the autoequivalences of Lemma X). Then

| X | m = 2 | m = 3 | m = 4 | m = 5 |
|---|---|---|---|---|
| very general ppav | O | O | **(2)** | **(2)** |
| general Prym | O | O | (2) (it is the very general ppav) | (2) (same) |
| Jacobian | O | O | O | O |

and for every ppav of dimension 4 or 5, I\_X is O or (2). **For m = 4: I\_X = O exactly when the minimal curve class θ\_3 is algebraic, and I\_X = (2) otherwise.** For m = 5: if I\_X = O then θ\_4 is algebraic; the converse holds on Jacobians and is open in general (remark below).

(d) Under the dictionary the pairs of carried classes reach the Weil coordinates in ζ\_0·I\_X² : all of O on Jacobians, 4·O on the very general fourfold and fivefold. So on the very general fourfold the smallest diagonal pair is the pair (2v, 2v) of the Prym note: 4 combs, degree 181,440, rank 24.

*Proof of (c).* Upper bound: by Engel, de Gaay Fortman and Schreieder (arXiv 2507.15704, version 4 of 1 December 2026, Theorem 1.1; this version replaces an argument in which the authors found a gap, and we have not checked the new one) every curve class on the very general ppav of dimension at least 4 is an even multiple of θ\_(m−1). For a K-class x the class c\_(m−1)(x) is the class of an algebraic one-cycle, so its coefficient on θ\_(m−1), a polynomial in the v\_k (Newton's identities), is even, and the same holds for every image of x under the twist T and the Fourier transform S. The program `carried_lattice.py` (exact, m = 2 to 7; saved output `carried_lattice.out`) gives: for m = 4 and m = 5 none of the three non-zero residues of P\_X(Z)/2 passes (a, b, a + b; for m = 5 the allowed classes modulo 2 are the subgroup v\_1 ≡ v\_2, v\_3 ≡ v\_4). So I\_X ≠ O. Lower bound: the simple semi-homogeneous bundles (classes (a\^(m−i) b\^i)\_i), the point, and the structure sheaf of an Abel–Prym curve (class 2θ\_(m−1)), closed under T, S and products, generate a lattice that contains 2·P\_X(Z) (same output: index 4 in Z\^5 for m = 4, index 8 in Z\^6 for m = 5). So 2O ⊆ I\_X ⊊ O, and 2O is a maximal ideal (O/2 = F\_4). On a Jacobian the structure sheaves of the W\_k have Chern characters θ\_(m−k) + higher terms, a unitriangular family, so ch(K\_0) contains the whole Θ-lattice and I\_X = O. For m = 2, 3 every θ\_k is algebraic and integral generators exist (same output, index 1). An arbitrary ppav of dimension 4 or 5: sheaves specialise with their Chern characters and every ppav of these dimensions is a limit of Pryms, so 2O ⊆ I\_X always, and I\_X is O or (2). If I\_X = O, an object of class b exists and c\_(m−1) of it is an algebraic one-cycle with an odd coefficient on θ\_(m−1); with 2θ\_(m−1) algebraic this makes θ\_(m−1) algebraic. Conversely at m = 4, b = (0, 1, −1, 0, 1) = ch(O\_Θ) − θ\_3 + 2pt, so a one-cycle Γ of class θ\_3 gives b = ch(O\_Θ) − ch(O\_Γ) + n·pt. ∎

Remark on m = 5. b = (0, 1, −1, 0, 1, −1) = ch(O\_Θ) − (θ\_3 − 2θ\_4 + 2pt), so besides θ\_4 one needs an integral K-class with leading term θ\_3; on a Jacobian it is O\_(W\_2). Whether an algebraic θ\_4 forces one on a fivefold is not decided here (conjecture: yes). The same remark covers a curve Γ of class e·θ\_(m−1) with e odd (odd Prym–Tyurin exponent): at m = 4 it makes I\_X = O.

For m = 4 the whole carried lattice of the Θ-ring on the very general fourfold is {(r, d, c, e, f) : d ≡ c ≡ e mod 2}, of index 4: computed as the lower bound, and proved equal to the upper bound once the condition from c\_2 is added (θ\_2 with an odd coefficient is not algebraic, because θ\_2·Θ = 3θ\_3). The program uses the c\_3 condition alone, which is why its line "equals the upper bound" prints False at m = 4.

## 1.4 Holes

A hole here is a class of the lattice that no object carries (X side), or that no effective cycle of the stated kind carries (A side).

#### 1.4.1 The X side: residue holes, and what the calculus calls them

**R16 (carried ideal; residue holes).** proved for the plane lattice at m = 4, 5, under the same condition as Theorem T. When the target lattice is a module of rank one over a ring O and the carried classes are stable under the units, the carried classes form an ideal I, and the holes are the classes with non-zero residue in O/I. Such a hole is not a hole of positivity: no loan of effective classes inside the algebraic lattice fills it, and no multiple by a unit moves it. What fills it is a **key**: one class outside the algebraic lattice of the very general member whose arrival makes I = O. In the loan calculus (rules R1 to R9 in J02, R10 and R11 in J03, R12 to R15 in J04, Part II) this is a universal loan (R7) that is repaid only on a sublocus, and it shows up as glue (R14): the residue field is the glue group. Here:

- the key is the minimal curve class θ\_(m−1);
- the residue field is O/2 = F\_4; its three non-zero residues are the images of the units, F\_4\^× = μ\_3, so **the residue of a class of norm one is a cube root of unity: it names which third (which comb) the class pays for**;
- the locus where the key is returned is the locus where θ\_(m−1) is algebraic. It contains the Jacobians and their limits, and an effective curve of class θ\_(m−1) exists only there (Matsusaka, Hoyt); a non-effective one-cycle of that class elsewhere is not excluded by anything here;
- the dictionary is multiplicative, so the residue of a pair is the product of the residues: a pair is over a comb coordinate that is odd exactly when both classes are odd.

The norm-one class "needs the minimal curve class, algebraic on Jacobians only" is, in one line: **a residue hole of the carried ideal (2) ⊂ O, with key θ\_(m−1), residue field F\_4, returned on the Jacobian locus.**

#### 1.4.2 The list for m = 2, 3, 4, 5

Norms of O: 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, … The norms of 2O are 4 times these.

| m | X | holes among the plane classes | smallest carried class | a simple object for it |
|---|---|---|---|---|
| 2 | every ppav | none | N = 1, χ = −2 | O\_Θ (class b), the ideal of a point (class a) |
| 3 | every ppav | none | N = 1 | the ideal of one point in Θ (b); the ideal of a curve of class θ\_2 and one point (a) |
| 4 | Jacobian | none | N = 1, χ = 6 | the ideal, in Θ, of an Abel–Jacobi curve and one point (Result 32) |
| 4 | very general, general Prym | **every α ∉ 2O**: norms 1, 3, 7, 9, 13, 19, 21, 25, 27, … | N = 4 (2·unit), χ = 24 | the rank-two sheaf on Θ of class 2v of the Prym note |
| 5 | Jacobian | none | N = 1 | the ideal, in Θ, of W\_2 ∪ (an Abel–Jacobi curve) ∪ (n points), n the number of points where the curve meets the surface (below) |
| 5 | very general, general Prym | every α ∉ 2O | N = 4 | carried in K\_0 (computed); no simple object built here |

Among the holes on the very general fourfold is the class of Result 31's F\_d itself: α\_d = ∓3√−3·ζ\_d is odd. F\_d lives at the split point E\^4 only; on the very general fourfold only its double is carried.

**The object at m = 5 on a Jacobian.** proved. For a non-hyperelliptic curve of genus 5, ch(O\_(W\_2)) = θ\_3 − 3θ\_4 + 6pt (W\_2 ≅ C\^(2), K = θ + 2x, χ(O) = C(4, 2) = 6) and ch(O\_C) = θ\_4 − 4pt. With Z = W\_2 ∪ C' ∪ {n points} inside Θ = W\_4, where C' is a translate of C in Θ meeting W\_2 in n points, ch(O\_Z) = θ\_3 − 2θ\_4 + 2pt, and ch(O\_Θ) − ch(O\_Z) = (0, 1, −1, 0, 1, −1) = b. The ideal of Z in Θ is torsion free of rank one on the integral divisor Θ, hence simple. This continues Result 32's table (O\_Θ; a point; a curve and a point; a surface, a curve and points).

idea. m = 6: the autoequivalence acts trivially on the plane (3 | m), so I\_X need not be an ideal; `carried_lattice.out` finds b allowed modulo 2 and a, a + b not. The carried classes of the plane on the very general sixfold are then a sublattice between 2·P and P that is not unit-stable; which one is open (the program's lower bound has no Prym input for m ≥ 6).

#### 1.4.3 The A side

**Theorem C (the comb in closed form, on every A).** proved. Let pr\_u: X ⊗ O → X be the projection with kernel X ⊗ u, for u = 1, ω, ω². Then for every ppav X

    z_d = Σ over i + j + k = m with j + 2k ≡ d (mod 3) of   pr_1^*θ_i · pr_ω^*θ_j · pr_ω²^*θ_k

is the comb (1, ω\^(−d)) of L.

*Proof.* With c\_u = pr\_u\^\*Θ one has c\_1 + c\_ω + c\_ω² = Θ' and c\_1 + ωc\_ω + ω²c\_ω² = −(x\_1 + ωx\_2 + ω²x\_12), whose m-th divided power is W. So Σ\_d u\^d z\_d = (c\_1 + uc\_ω + u²c\_ω²)\^m/m! equals Θ'\^m/m!, W, W̄ for u = 1, ω, ω², and z\_d = (Θ'\^m/m! + ω\^(−d)W + ω\^d W̄)/3. ∎

Consequences.

1. proved. On a Jacobian square J ⊗ O every comb is effective, for every genus m: pr\_u\^\*θ\_i is the class of pr\_u\^(−1)(W\_(m−i)), and z\_d is a sum of intersections of three general translates. At the split point the same formula reproduces the weights 3\^(j−1) of Result 29 (each letter 0 arises from the three pairs of distinct units).
2. proved. On every X the class 4·z\_d is algebraic for m = 4 (each term needs at most the factor 2 for a θ\_3 or for one θ\_2, and 4 for two θ\_2), which is also what the dictionary gives (Theorem T (d)). On X ⊗ O for the very general fourfold z\_d itself is not algebraic, by Theorem C6 of J06 (*The necklace law and the carried ideal*, Part II, section 2.4) and under the same condition as Theorem T; whether 2z\_d is algebraic is open. computed (`product_point_test.py`, exact; saved output `product_point_test.out`): the even-curve test applied to all products of a class of L with divisor monomials gives no obstruction for m = 4, 5.
3. The Fourier dual of the formula is the Pontryagin form Z\_d = Σ q(1)\^[a] q(ω)\^[b] q(ω²)\^[c] of G39, Part II; see section 2.

**Holes on the A side.**

- Jacobian squares, every genus m: proved (Theorem M, section 2.2): m·v is a sum of images of products of symmetric powers of the curve for every v in the cone of L, with at most 5·C(m+1, 2) terms. So every hole of the image monoid is filled by its m-th multiple; on the boundary the question is which multiples k·sq(γ) are reached.
- Genus three: proved (Theorem R, section 2.2). For primitive γ prime to √−3, the class sq(γ) itself is a sum of such images exactly when γ = u·δ³ (a comb ray pushed forward by multiplication by δ). For γ ≡ ±1 mod 3 or √−3 | γ, and γ not ±δ³, ±√−3·δ³, the multiples reached are exactly the multiples of 3: sq(γ) and 2·sq(γ) are holes of the image monoid. On the rays of 3 + 2ω, 4 + ω, 5 + 2ω (norms 7, 13, 19), which the proof does not cover, only multiples of 3 are reached for k ≤ 13, 8, 6 (computed); larger multiples prime to 3 are reached, the first at k = 19, 20, 43 (section 2.2). The smallest holes are sq(γ) and 2·sq(γ) for N(γ) = 7, degrees 7,560 and 15,120. On the reflected ray the holes are k = 1, 2, 4, 5, 7, 8 (the semigroup ⟨3, 10, 11⟩ of G39); on the comb rays there is none. All of these are integral algebraic classes (the three combs generate L): they are holes of effectivity by images, not of algebraicity.
- Very general X of dimension 4: the comb itself is not algebraic, under the condition of Theorem T (consequence 2 above); 4 combs are. The candidate (7, 1 ± 4√−3) of J04, Part II, section 2.3, is sq(3 + 2ω): by Theorem T (d) pairs of objects reach only the Weil coordinates in 4O, so the dictionary gives 4·sq(3 + 2ω)-type coordinates and nothing smaller.

## 2. The genus-three image results in the plane lattice, and what the lattice adds

Inputs: G39, Part II, and the image study (see the credits). Notation of section 1: O = Z[ω], L the plane lattice on A = J ⊗ O, sq(γ) = (N(γ), γ²).

## 2.1 The image results in the language of the lattice

C is a curve of genus m with Jacobian J; for a ∈ O the map p ↦ AJ(p) ⊗ a sends C into A = J ⊗ O, and q(a) is the class of the image. Pontryagin products of the q(a) are the classes of images of products of symmetric powers of C: a **monomial** is Π\_s q(a\_s)\^[r\_s] with distinct slopes a\_s and Σ r\_s = m, the push-forward of the fundamental class of Π W\_(r\_s) under the sum map. A monomial is a positive multiple of its reduced image, and the multiple is 1 except where the sum map is not birational (section 2.3).

**Lemma P (coordinates).** proved.

1. q is a quadratic form on O with values in H\_2(A): q(a) = N(a)·t + a²·x + ā²·y for three classes t, x, y, eigenvectors of the unit action.
2. Z\_j\^(n) := Σ over a + b + c = n with b + 2c ≡ j (mod 3) of q(1)\^[a] q(ω)\^[b] q(ω²)\^[c] equals 3\^(n−1)(t\^n + ω\^(−j) x\^n + ω\^j y\^n)/n!. For n = m these are the three combs, the Fourier duals of the classes z\_d of Theorem C in section 1.4.3.
3. The plane lattice is L = {3\^(m−1)(X t\^m + C x\^m + C̄ y\^m)/m!}, and sq(γ) = 3\^(m−1)(N(γ) t\^m + γ² x\^m + γ̄² y\^m)/m!.
4. Multiplication by γ ∈ O on A acts by [γ]\_\*(X, C) = (N(γ)\^m X, γ\^(2m) C). So units permute the three combs when 3 ∤ m and fix them when 3 | m (genus three), and [δ]\_\* carries the ray of γ to the ray of δ\^m γ.

*Proof.* The push-forward of [C] under v ↦ v ⊗ a is Λ² of a map linear in a, hence quadratic in a; the decomposition is the one into unit eigenvectors. For 2: Σ\_j u\^j Z\_j\^(n) = (q(1) + u q(ω) + u² q(ω²))\^n/n!, and q(1) + u q(ω) + u² q(ω²) is 3t, 3x, 3y for u = 1, ω, ω². 3 and 4 follow. ∎ (Checked for m = 2..5 by `square_map_checks.py`, item 3 of `square_map_checks.out`.)

In these terms the results of G39 and of the image study read as follows (genus three, 3\^(m−1)/m! = 3/2).

- The classes Z\_j of G39 are the three combs, and the reflected class X = −Z\_0 + 2Z\_1 + 2Z\_2 is **sq(√−3) = (3, −3)**, the first boundary class of L outside the comb triangle. Its ray is the ray of the norm-3 class on the J side, the class that Result 31's object F\_d is a multiple of.
- 9·X\_refl = [√−3]\_\* Z\_0: the four-image presentation at k = 9 of the image study is the comb pushed forward by multiplication by √−3 (Lemma P.4: (27, (√−3)\^6) = 9·(3, −3)).
- An image with slopes a\_1, a\_2, a\_3 and slope product Π = a\_1a\_2a\_3 has plane part (b\_T/9)·sq(Π), b\_T = 6/Π r\_s!. Since sq(γ) spans an extreme ray of the cone of positive semidefinite forms, every image in a presentation of k·sq(γ) has Π ∈ Z·γ: on the reflected ray this is the condition of G39, Part II, section 2, that every product of three slopes is an integer multiple of √−3.
- With z\_i = a\_i/ā\_i and S = z\_1 + z\_2 + z\_3, the seven remaining coordinates of the degree-three part of the Pontryagin algebra vanish exactly when the weighted averages satisfy **E S = 0, E S² = 0, E |S|² = 3** (weights n\_T b\_T N(Π\_T)). These three moment equations hold on every ray, not only the reflected one. A μ\_3-orbit of images kills the first two, leaving one real equation; the four-image families of the image study, an orbit and a centre, are the solutions N(A) − 3m\_0² = e² of that equation.

## 2.2 What the lattice gives: every ray at once

**Theorem M (m·sq(γ) from C(m+1, 2) monomials).** proved; checked for m = 2..5 and γ of norm 1, 3, 4, 7, 13 in `square_map_checks.out`, and for m = 3 by the exact searches of `ray_semigroups.out`. For every genus m and every γ ∈ O,

    Σ_j Z_j^(m−1) · q(ω^(−j) γ)  =  m · sq(γ).

The left side is a sum of C(m+1, 2) monomials (six in genus three, ten in genus four). Consequently, on every Jacobian square J ⊗ O:

1. m·sq(γ) is effective for every γ;
2. m·v is effective for every class v of the cone of L, by at most 5·C(m+1, 2) monomials (Lemma Q.4), at most 4·C(m+1, 2) on the boundary;
3. for 3 | k the class k·sq(γ) in genus three needs at most 6·s(k/3) ≤ 24 monomials, s(n) the least number of squares with sum n; for 24 | k on the reflected ray at most 4·s(k/24) ≤ 16 (the four-image presentation at k = 24 of the image study, scaled by squares).

*Proof.* By Lemma P, Z\_j\^(m−1) = 3\^(m−2)(t\^(m−1) + ω\^(−j) x\^(m−1) + ω\^j y\^(m−1))/(m−1)! and q(ω\^(−j)γ) = N(γ) t + ω\^j γ² x + ω\^(−j) γ̄² y. In the sum over j every cross term carries a non-trivial character of μ\_3 and vanishes; the three diagonal terms give 3·3\^(m−2)(N(γ) t\^m + γ² x\^m + γ̄² y\^m)/(m−1)! = m·sq(γ). For 3: k/3 = Σ e\_i², and 3e²·sq(γ) = 3·sq(eγ). ∎

So the presentation of the reflected class at k = 3 in G39, Part II, section 3, is the case γ = √−3 of an identity that holds on every ray and in every genus. It is the comb formula with one letter set free.

**Theorem R (the other rays, genus three).** proved for the monoid generated by monomials. Let γ be primitive. Call γ **cubic** when γ = u·δ³ or γ = u·√−3·δ³ with u a unit and δ ∈ O: by Lemma P.4 these are exactly the rays [δ]\_\* of the three comb rays and of the reflected ray.

1. Suppose γ ≡ ±1 mod 3 (the ray is congruent to the comb Z\_0 modulo 3) or √−3 | γ, and γ is not ±δ³ and not ±√−3·δ³. Then k·sq(γ) is a sum of monomials ⇔ 3 | k: the semigroup of the ray is 3N.
2. Suppose √−3 ∤ γ. Then sq(γ) itself (k = 1) is a sum of monomials ⇔ γ = u·δ³.

So the first multiple is 1 on the comb rays and their images, and 3 on every ray covered by item 1, against ⟨3, 10, 11⟩ on the reflected ray (G39).

*Proof.* "⇐" in 1 is Theorem M; in 2 it is [δ]\_\* of a comb. For "⇒" push forward by f\_μ: J ⊗ O → J, v ⊗ a ↦ Tr(μa/√−3)·v, μ = u + vω ∈ O. It is a ring homomorphism for the Pontryagin product, f\_μ(q(a)) = ℓ\_a(u, v)²·[C] with the integral linear form ℓ\_a = Tr(μa/√−3), and [C]\^[r\_1]·[C]\^[r\_2]⋯ = (3!/Π r\_s!)·[J]. With Lemma P, f\_μ(sq(γ)) = G\_γ(u, v)·[J], G\_γ = 2N(P) + p\_1², P = μ³γ = p\_0 + p\_1ω. So a presentation k·sq(γ) = Σ n\_T·T gives the identity of integral sextic forms

    Σ_T n_T · b_T · Π_i ℓ_(a_i)(u, v)²  =  k · G_γ(u, v),   b_T = 6/Π r_s! ∈ {6, 3, 1}.

(Check with (u, v) = (1, 0): the six monomials of the reflected ray at k = 3 give 3 + 24 + 3 = 30 = 3·(6 + 4); those of γ = 3 + 2ω give 3 + 24 + 27 = 54 = 3·(14 + 4).) b\_T = 1 only for a monomial q(a)\^[3]; by calibration a³ ∈ Z·γ, which forces γ = ±δ³ or ±√−3·δ³. Otherwise the left side is zero modulo 3 as a polynomial. On the right, μ³ ≡ u³ + v³ and N(μ) ≡ (u + v)² modulo 3, so with γ = g\_0 + g\_1ω

    G_γ ≡ (2N(γ) + g_1²)·(u³ + v³)²   (mod 3),

and 2N(γ) + g\_1² is ≡ 2 when γ ≡ ±1 mod 3 (N ≡ 1, g\_1 ≡ 0) and ≡ g\_1² ≡ 1 when √−3 | γ. So 3 | k. This is item 1, and item 2 for γ ≡ ±1 mod 3.

Item 2 for the remaining rays (√−3 ∤ γ, 3 ∤ g\_1; no monomial with b\_T = 1 is calibrated there, since ±δ³ ≡ ±1 mod 3). The coefficient of x³ gives Σ n\_T b\_T e\_T² = 9k, where Π\_T = e\_T γ. For k = 1 and b\_T ∈ {3, 6} this leaves at most three monomials, and the moment equations E S = 0, E S² = 0, E |S|² = 3 of section 2.1 cannot hold on one or two values of S. So there are three monomials of type q(a\_i)\^[2] q(c\_i), with equal weights and S\_1, S\_2, S\_3 the three cube roots of one number, |S\_i|² = 3. Here S\_i = 2z\_(a\_i) + z\_(c\_i), and |S\_i|² = 3 means z\_(a\_i)/z\_(c\_i) = ω\^(±1), that is c\_i ∈ Q·ω\^(±1)·a\_i. Then ±γ = a\_i²c\_i ∈ Q·ω\^(±1)·a\_i³, and a primitive γ of that form, prime to √−3, is u·δ³. ∎

computed (programs `ray_semigroups.py`, `ray_semigroups_norm7.py` and `ray_semigroups_types.py`; saved outputs `ray_semigroups.out`, `ray_semigroups_norm7.out` and `ray_semigroups_types.out`). For a given k the monomials that can occur are finitely many (the slopes are in O and their product is e·γ with e² ≤ 9k), so each line below is an exhaustive integer programme, and each solution was verified in exact arithmetic:

| ray γ | norm | type modulo 3 | multiples k reached | least number of monomials |
|---|---|---|---|---|
| 1 (comb Z\_0) | 1 | ≡ 1 | 1, 2, 3, 4 (all tested) | 4, 8, 12, 13 |
| √−3 (reflected) | 3 | √−3 divides γ | 3, 6, 9, 10, 11, 12 of k ≤ 12 | 6, 12, 4, 16, 12, 6 |
| 3 + 2ω | 7 | 3 ∤ g\_1 | 3, 6, 9, 12 of k ≤ 13 | 6, 12, 18, 6 |
| 4 + ω | 13 | 3 ∤ g\_1 | 3, 6 of k ≤ 8 | 6, 12 |
| 5 + 2ω | 19 | 3 ∤ g\_1 | 3, 6 of k ≤ 6 | 6, 12 |
| ω (comb Z\_1 or Z\_2) | 1 | 3 ∤ g\_1 | 1, 2, 3 (all tested) | 3, 6, 9 |
| 1 + 3ω | 7 | ≡ 1 | 3, 6 of k ≤ 7 | 6, 12 |
| −1 + 4ω = √−3·(3 + 2ω) | 21 | √−3 divides γ | 3 of k ≤ 4 | 6 |

The rows of 1 + 3ω and −1 + 4ω are instances of item 1. The rays of 3 + 2ω, 4 + ω, 5 + 2ω are of the type that item 1 does not cover (a comb ray Z\_1 or Z\_2 is of this type and reaches k = 1 with three monomials of weight b\_T = 3, so no argument modulo 3 can cover them). In the range of the table the multiples of 3 are still the only ones reached, but this does not persist.

fixed. Two conjectures suggested by the table are false. The first said that on every primitive ray that is not cubic the semigroup is 3N. This is true on the rays of Theorem R.1 and false on the remaining type: on the ray of 3 + 2ω the semigroup is ⟨3, 19, 23⟩, on those of 4 + ω and 5 + 2ω it is ⟨3, 20⟩ and ⟨3, 43, 47⟩ (computed exactly in J06, Part II, section 3.3). The presentation at k = 19 uses eighteen monomials: five times each of the slopes {ω, 1, 1 + 3ω}, {1, 1 + ω, 2 − ω}, {ω, 1 + ω, 3 + 2ω}, and once each of {1 − ω, 1 − ω, 1 + 3ω}, {1 + 2ω, 1 + 2ω, 3 + 2ω}, {2 − ω, 2 + ω, 2 + ω}. The second said that on these rays the least number of monomials for k·sq(γ) is 6·s(k/3) for every k divisible by 3. It is 6, 12, 18, 6 for k = 3, 6, 9, 12 on the ray of norm 7, but only 15 at k = 33. What remains is that 24 monomials are needed at k = 21 on the three rays above (computed there).

## 2.3 Monomials and reduced images

proved. For every curve the sum map is birational onto its image for a monomial with three pairwise independent slopes, for q(a)\^[2]q(c) with a, c independent, and for q(a)q(na)q(c) with n ≠ 0, ±1 and c independent of a up to translations stabilising the surface C + nC. (Two points with the same image differ by an element of the kernel of J³ → J ⊗ O, which is a copy of J times a finite group; the points of C × C × C that have a second preimage form a family of dimension at most 2, because C − C is a surface in J and a non-zero s has finitely many pairs p' − p = s.) For q(a)q(−a)q(c) the degree is 2 on hyperelliptic curves and 1 otherwise: these are the doubled squares of the image study.

(G39 states, in Part II, section 1, that monomials and reduced images generate the same semigroup on the reflected ray; only the statement above is used here.) So Theorem R holds for reduced images as well, with one case left: a surface C + nC, |n| ≥ 2, stable under a translation of order 3. That is not excluded here for special curves; for b\_T it would turn a 6 into a 2. conjecture: it does not occur.

## 2.4 The bound of twenty

The image study proves: four images only at k = 9 or k = 24·4\^a·u; five when 3 ∤ k; twenty always suffice on the reflected ray.

What the lattice gives without the special types of the image study: Theorem M.3, at most 24 for 3 | k on every ray and 16 for 24 | k on the reflected ray. It does not give twenty for 3 ∤ k: on the reflected ray those k need the monomials q(a)\^[3] (the types R and D of G39, Part II, section 3), which exist only on the rays of ±δ³ and ±√−3·δ³. So **twenty is a statement about the reflected ray and its images under [δ]\_\*; on the rays of Theorem R.1 the bound is 24 (proved), and we conjecture that it is sharp there.** On the rays of 3 + 2ω, 4 + ω and 5 + 2ω it is attained at k = 21 (computed in J06, Part II, section 3.4).

computed (`reflected_lengths2.py`, run with the arguments 1500 3 and 700 6; saved outputs `reflected_lengths.out` and `reflected_lengths_r6.out`): inside the ten types of G39, paying a multiplicity n by s(n) squares, the reflected ray needs at most **18** images for every k in its semigroup with k ≤ 700 (r\_i ≤ 6), and at most 17 on non-hyperelliptic curves (doubled squares allowed); 18 is attained at k = 221, 262, 362, 413, 466, 514, 605, 637, 682, and 17 at k = 413 only. For 3 | k the maxima are 16 and 15. With r\_i ≤ 3 and k ≤ 1500 the maximum is 19 (at k = 1277), which the larger r\_i are expected to lower. These are upper bounds for the least length (squares only), so they do not replace the exact table of the image study for small k (k = 16: 13 here, 11 there).

conjecture. Eighteen images suffice for every k on the reflected ray, and sixteen when 3 | k. X26 states this as a theorem for reduced images, with the bounds 15, 17 and 18 for k ≡ 0, 1, 2 modulo 3; see also J06, Part II, section 3.4.

## 2.5 Objects against images

proved. The three combs generate L over Z. So on a Jacobian square every class of L is an integral algebraic class, and the holes of sections 1.4.3 and 2.2 are holes of effectivity only: sq(3 + 2ω) (degree 7,560) and its double are differences of effective classes and are not sums of monomials (computed above for this ray).

idea. On a genus-three Jacobian every class α of the plane lattice on J is carried by an object F (Theorem T, section 1.3). The diagonal pair (F, F) gives an object on A whose c\_3 has Weil coordinate 2ζ\_0α² (Theorem D.4, (m − 1)! = 2), while the monomials give 3·sq(α) (Theorem M). If the object is a sheaf whose c\_3 is represented by an effective calibrated cycle, it fills the multiple k = 2, which the monomials cannot reach on a non-cubic ray, and then every k ≥ 2 is filled. The first test is α = 3 + 2ω.

## 3. The rank-5 leaves, determinant 3, the start of rank 6, and W = 18

## 3.1 The hole test on all 373,248 leaves of rank 5: closed

computed with the program for the hole test that is published with J04, the file primitive\_holes\_par.py there (ring Z[ω], rank 5; 76.5 s on 12 processes; exact integer test of every leaf). The saved output of this run is not published. The reduction tree of rank 5 over Z[ω] has 47,887 nodes and 373,248 leaves; **every leaf has determinant 2 and every leaf is a primitive hole** (373,248 tested, 373,248 holes, none skipped). This closes item 5 (first part) of the open list of J04, Part II, section 5.4. It confirms leaf by leaf what Theorem H5 of J04, Part II, says: with Proposition H′ there and Feit's classification all of them are copies of K10 = v\^⊥ ⊂ K12 (Feit's U5 ⊂ U6).

## 3.2 Holes of determinant 3: the first one is E6 ⊗ O, in rank 6

**Lemma B (base change of holes).** proved. Let R be a positive definite integral Z-lattice with Gram matrix H. Then H is a primitive hole over Z[ω] (and over Z[i]) exactly when it is one over Z, that is when min(R\^\*) > 1; and the dual minimum is the same.

*Proof.* The dual of R ⊗ O is R\^\* ⊗ O, and for v = a + bω with a, b in R\^\* the Hermitian norm is Q(a) − B(a, b) + Q(b) ≥ (Q(a) + Q(b))/2, which is at least min(R\^\*) when both are non-zero and equals Q(a) or Q(b) otherwise. Over Z[i] the norm is Q(a) + Q(b). ∎

**Theorem H6 (rank 6 and the first hole of determinant 3).** proved.

1. E6 ⊗ O is a primitive hole of rank 6 over Z[ω], of determinant 3, with dual minimum 4/3 and cyclic discriminant module O/3. With section 3.1 (no leaf of determinant 3 in rank 5) **it is in the least possible rank: the first Eisenstein hole of determinant 3.**
2. Rank 6 therefore has at least two primitive holes, K12 (determinant 1) and E6 ⊗ O (determinant 3). In the same way E7 ⊗ O is a hole of rank 7 and determinant 2 (dual minimum 3/2), and E8 ⊗ O one of rank 8 and determinant 1.
3. The integer monoid of sums of squares of integral linear forms has its first hole at E6, in rank 6 (known: Mordell, Ko; it is min(E6\^\*) = 4/3 > 1 together with their theorem that there is none in rank at most 5); over Z[ω] the first hole comes one rank earlier (K10, rank 5, determinant 2) and E6 survives as the second kind.

*Proof.* min(E6\^\*) = 4/3, min(E7\^\*) = 3/2, min(E8) = 2, and Lemma B. ∎

**Proposition H3 (gluing in determinant 3; two types).** proved. Let M be a primitive hole of rank n with det M = 3 and M\^#/M ≅ O/3, generated by y. Then h(y, y) ≡ ε/3 mod Z with ε = 1 or 2, independent of the generator: the type of M.

- Type 2: M = w\^⊥ for a vector w of norm 3 in a unimodular lattice L of rank n + 1 and minimum 2 (glue with ⟨3⟩, whose generator w/3 has norm 1/3). Conversely such a section is a hole exactly when no minimal vector x of L has |h(x, w)|² = 3; otherwise its dual minimum is exactly 1 (Lemma H of J04, Part II, section 4.1, with t = 3).
- Type 1: M = A\^⊥ for a sublattice A with Gram matrix (2, −1; −1, 2) (two minimal vectors with inner product −1) in a unimodular lattice L′ of rank n + 2 and minimum 2 (glue with A, whose dual has minimum 2/3).

*Proof.* 3h(y, y) = h(3y, y) is an integer, prime to 3 because the discriminant form is non-degenerate; a generator changes by a unit of O/3, of norm ≡ 1. Type 2: L = M ⊕ Ow + O(y + w/3) is integral (norm h(y, y) + 1/3), of determinant 1, and its vectors outside M ⊕ Ow have norm greater than 1 + 1/3, so at least 2. Type 1: the same with a generator of A\^#/A, of norm ≡ 2/3; the new vectors have norm greater than 1 + 2/3. ∎

computed (`k12_norm3_sections.py`, exact; saved output `k12_norm3_sections.out`). K12 has 756 vectors of norm 2 and 4032 of norm 3, and **every vector w of norm 3 has exactly 90 minimal vectors x with |h(x, w)|² = 3.** So every section of K12 by a vector of norm 3 has dual minimum exactly 1: it lies on the boundary and is not a hole, in agreement with section 3.1.

What the two types give in small rank (the facts used are named):

| rank | determinant | holes |
|---|---|---|
| 5 | 2 | K10 only (Theorem H5 of J04, Part II; all 373,248 leaves) |
| 5 | 3 | none (computed, section 3.1) |
| 6 | 1 | K12 only (Feit) |
| 6 | 2 | sections of unimodular lattices of rank 7 and minimum 2; none if Feit's list in rank 7 is I\_7 and K12 ⊕ I\_1; the list is quoted from memory and was not re-checked |
| 6 | 3, type 2 | the same lattices of rank 7, by vectors of norm 3; none under the same proviso |
| 6 | 3, type 1 | E6 ⊗ O = A\^⊥ in E8 ⊗ O (proved to be a hole; in E8 ⊗ O the pairs of minimal vectors with inner product of norm 1 form one orbit, so it is the only one from E8 ⊗ O) |
| 7 | 2 | E7 ⊗ O = v\^⊥ in E8 ⊗ O, among others |

A public source that shows both gluings at work in high rank: Abdukhalikov and Scharlau, arXiv 0710.3664, section 3 (a unimodular lattice of rank 15 obtained from a lattice of rank 14 and discriminant 2, and another from a lattice of rank 13 and discriminant 3 glued to A\_2).

Open: rank 6 with determinant 3 and discriminant (O/√−3)² (a plane cannot be the glue partner: a lattice of rank 2, determinant 3 and that discriminant would have Gram matrix (3a, √−3·b; −√−3·b̄, 3c) with 3ac − N(b) = 1, and N(b) ≡ 2 mod 3 is impossible), and determinant at least 4.

## 3.3 The start of rank 6

computed. The program is the hole test published with J04, with two additions: a choice of prefixes, and a count of determinants for each prefix. The invariants of the two printed leaves come from a further program, in exact arithmetic. Neither program is published, and their outputs are not published either. The reduction tree of rank 6 over Z[ω] has 5,233 prefixes at depth 3.

- Of the first 13 prefixes the six odd-numbered ones (1, 3, 5, 7, 9, 11) each carry a subtree of 47,852 nodes and 933,120 = 2⁸·3⁶·5 leaves (about 894 s each on one process; determinants not printed in that run); the seven even-numbered ones are empty.
- **Prefix 951: 5,402 nodes, 20,736 = 2⁸·3⁴ leaves, all of determinant 3, and all 20,736 are primitive holes** (exact test of every leaf). The two leaves printed have 216 vectors of norm 2 and dual minimum 4/3 attained by 162 vectors, exactly the invariants of E6 ⊗ O (72·3 roots; 54·3 minimal vectors of E6\^\*). So the tree finds Theorem H6 by itself.
- Prefixes 1427 and 1903: 6,085 nodes and 10,368 leaves each, all of determinant 63, all tested, none a hole.
- Prefix 1 with determinants: its 933,120 leaves are 62,208 of determinant 4 and 870,912 of determinant 9 (counted, not tested).
- Prefix 4283: 4,981 nodes, 33,696 leaves, 31,104 of determinant 81 and 2,592 of determinant 87, all tested, none a hole.
- Of the twelve sampled prefixes (1, 475, 951, 1427, 1903, 2379, 2855, 3331, 3807, 4283, 4759, 5231) one more was empty and six had not finished when the run was stopped at 1800 s.

So in the sample the holes are exactly the leaves of determinant 3, and the leaves of determinant 63, 81, 87 are not holes; the leaves of determinant 4 and 9 are untested. No leaf of determinant 1 or 2 appeared in the sample (K12 itself must be somewhere in the tree).

The whole tree is of the order of 10⁹ leaves and tens of hours on twelve processes at this rate: it is a long computation.

idea. Before a full run of rank 6: (i) count determinants first and test only what the table of section 3.2 does not settle; (ii) the leaves of one of the large prefixes are 933,120 = 2.5 × 373,248, the rank-5 tree again: quotient by the automorphisms of K10 before extending.

## 3.4 W = 18 at m = 4 in the principal model: narrowed, not decided

Setting: pieces are abelian subvarieties P of dimension m in E\^m × E\^m with Plücker vectors p\_P in Λ\^m(K\^(2m)) = ⊕\_k Λ\^k ⊗ Λ\^k; a calibrated Weil design is Σ n\_P p\_P p\_P\^\* = W·1 + cE + c̄Eᵀ with W = |c|. Known from J04, Part II, section 2.4: W ≥ 18 at m = 4 (W ≥ 15 by Lemma S there, W ∈ 9Z by Proposition I there), and the comb image has W = 27.

**Lemma Rk (number of supports).** proved. A Weil design needs at least C(2m, m) − 1 distinct pieces, and at least C(2m, m) when it is not calibrated: 5, 19, 69 for m = 2, 3, 4. (The comb images have 5, 27, 141.)

*Proof.* W·1 + cE + c̄Eᵀ has the eigenvalue W on the C(2m, m) − 2 middle coordinates and W ± |c| on the plane of p\_∅ and p\_det; a sum of rank-one terms has rank at most their number. ∎

**Lemma Sep (the edge blocks are split).** proved. Let P be a piece that is not transverse to 0 × E\^m, with r = dim(P ∩ (0 × E\^m)) ≥ 1. Its blocks k < r vanish, and its block k = r is a product vector ξ ⊗ η with ξ ∈ Λ\^(m−r)K\^m ≅ (Λ\^r K\^m)\^\* and η ∈ Λ\^r K\^m decomposable and K-rational (the Plücker vectors of the projection of P to the first factor and of P ∩ (0 × E\^m)). The same holds from the other end for pieces not transverse to E\^m × 0. Hence, in a Weil design, with T the set of transverse pieces (graphs of g\_P) and a\_P = n\_P|p\_∅|²,

    F_1 := W·1 − Σ_(P ∈ T) a_P |g_P⟩⟨g_P|   on K^m ⊗ K^m

is a sum of projectors onto K-rational product vectors ξ ⊗ η: **F\_1 is separable over K.** The same holds for the block k = m − 1.

**Proposition Pr (product-type designs).** proved for the reduction, computed for the minimum (`w18_diagonal.py`, integer programmes with a limit of 60 seconds each; saved output `w18_diagonal.out`; m = 4 with product of the entries equal to 1 solved to optimality). Take the transverse pieces among the diagonal graphs diag(z\_1, …, z\_m), z\_i sixth roots of unity, with weights a(z), and fill with coordinate pieces. The design equations are the vanishing of the Fourier coefficients of a at the characters e ∈ {−1, 0, 1}\^m other than 0 and ±(1, …, 1). The least W is **3, 9, 27 for m = 2, 3, 4**: the comb image is optimal among product-type designs, and no product-type design has W = 18. (The case Π z\_i = −1 is carried to Π z\_i = 1 by z\_1 ↦ −z\_1; the direct programme for it at m = 4 did not finish and is not used.)

**Proposition Gr (orbit designs) and the cyclic candidate of order 18.** proved. Let H be a finite subgroup of SL\_m(O), unitary for the standard form, and take the transverse part to be the graphs of the elements of H with weight 1. Then W = |c| = |H|, and the transverse part satisfies the first row of the design and stays below W·1 on the middle blocks exactly when the representation Λ¹ ⊕ … ⊕ Λ\^(m−1) of H contains no trivial constituent and contains each irreducible σ at most dim σ times. For m = 4 the cyclic group of order 18 generated by

    g = (the 3 × 3 companion matrix of x³ − ζ_6) ⊕ (ζ_6^(−1))

passes this test: its eigenvalues are ζ\_18\^j for j = 1, 7, 13, 15, and the characters in Λ¹, Λ², Λ³ are j = 1, 7, 13, 15; 2, 4, 8, 10, 14, 16; 3, 5, 11, 17, fourteen distinct non-trivial characters. It has W = 18, the least value allowed. **It cannot be completed to a design.** In block 1 the transverse part is 18 times the projector onto K[g] ⊗ C, and K[g] = F × K with F = K[x]/(x³ − ζ\_6) a field (x³ − ζ\_6 is irreducible over K because ζ\_6 = −ω² is not a cube in K). A rational product vector ξ ⊗ η orthogonal to K[g] has ξ ⊥ K[g]η; if η has a non-zero component in the 3-dimensional block then K[g]η contains the block, and if moreover η\_4 ≠ 0 it is everything. So the rational product vectors in the range of F\_1 lie in the fourth row or the fourth column, a space of dimension 6, while F\_1 has rank 16 − 4 = 12. By Lemma Sep there is no completion.

What this leaves. A design with W = 18 at m = 4 needs at least 69 pieces, at least 15 transverse ones with Σ a\_P = 18, a separable F\_1 and F\_3, and it is neither of product type nor the orbit of the cyclic group above. conjecture: there is none, and the least calibrated design at m = 4 is the comb image, W = 27.

idea. Lemma Sep turns the search into arithmetic: the span of the transverse graphs g\_P in M\_m(K) must have an orthogonal complement spanned by K-rational matrices of rank one. For an orbit design this says that the algebra K[H] has only K-split factors on the part that the middle block sees, which is why the comb's group (diagonal, entries in μ\_3) works and a group with a cubic field factor does not. The next candidates are the non-abelian groups of order 18 inside SL\_4(K) with split group algebra.

## 4. Answers, questions, corrections and the open list

## 4.1 Answers to Part I

1. Part I, section 4, on why m = 4 must fail for the bare F\_d: the class statement is Theorem T (c), conditional on the theorem of Engel, de Gaay Fortman and Schreieder. On the very general fourfold no object has class v′, 3v′ or any α ∉ 2O; there is no need to restrict to the lattice of line bundles and points. "2v should deform everywhere" matches I\_X = (2).
2. Conjecture I of Part I then reads, on the symmetric slice at m = 4: the gluing deforms exactly where θ\_3 is algebraic. By section 1 of this part that is one condition on the class with residue in F\_4, and the residue of F\_d is ζ\_d, the label of its third.
3. The unpublished note for Part I, section 5, states that the class of a word lies in "a copy of Z[ω] on which the rotation acts by a unit". On the abelian side the unit is ω\^m (Lemma X). For 3 | m the rotation is trivial on the lattice and the carried classes need not form an ideal (m = 6: b passes the test modulo 2, a and a + b do not).

4. The three questions of Part I, section 6. (a) The pairs (F\_d, F\_d′) at m = 4 have Weil coordinate C = 27·ζ\_0ζ\_dζ\_d′; X moves with the twist and is 9, 0 or −9 at twist zero (computed by hand from Theorem D.2); the calibrated class on the ray is 27 combs, degree 1,224,720. (b) idea, not checked: the moment system E S = 0, E S² = 0, E |S|² = 3 and the three hub laws are the same three isotypic parts under μ\_3. (c) proved in one direction: an odd residue is carried exactly where θ\_3 is algebraic, so a deformation of F\_d stays in one component of that locus and its first-order directions at E⁴ lie in the tangent cones of the components through E⁴, of which the Jacobian divisor gives 𝒮 = 0; equality needs that no other component passes through E⁴, which is open.

## 4.2 Questions for Part I

1. The identity Σ\_j Z\_j\^(m−1) q(ω\^(−j)γ) = m·sq(γ) is the comb formula with one letter set free; its cross terms die by a μ\_3 character sum. Is it the character-sum loan of J04, Part I, section 6, with loan zero? Then that loan has a closed form on every ray.
2. In the cone 𝔏\_m = {x\_l³ + y\_l³ = 0} of Part I, section 5: which union of words has class sq(√−3) at m = 3? On the Fermat side that is the reflected class as a sum of planes.
3. For the cubic fourfold instance (c, m, r) = (1, 6, 2): is the carried sublattice of the copy of Z[ω] an ideal, and which one?
4. Does a group of order 18 with split group algebra over K act on the box arrangement at m = 4? By Lemma Sep that is what a design with W = 18 needs.

## 4.3 Corrections

- fixed. The Prym note, the second of the steps that it lists as remaining for its candidate: the rank of E does not vanish for F\_1 = F\_2. It is χ(F\_2, F\_1) = (−1)\^(m/2)·3\^(m/2−1)·Tr(ᾱβ) for even m: 24 for (2v, 2v), 12 in absolute value for (2v, R(2v)).
- fixed. J04, Part II, section 4.1, the idea at the end of that section ("the same gluing with ⟨3⟩ … would give the holes of determinant 3 from the sections by vectors of norm 3"): that gluing gives one of two types only (Proposition H3), and for K12 it gives no hole at all (all 4032 sections have dual minimum exactly 1). The first hole of determinant 3 is of the other type: E6 ⊗ O in rank 6.

## 4.4 Open

1. Is 2z\_d algebraic on X ⊗ O for the very general fourfold X? (4z\_d is; z\_d is not, by J06 and under the condition of Theorem T.)
2. m = 5: does an algebraic θ\_4 force I\_X = O? m = 6: which sublattice between 2P and P is carried?
3. Genus three: a formula for the semigroups on the rays with 3 ∤ g\_1 that are not u·δ³ (known for norms 7, 13, 19); the exact lengths; eighteen images on the reflected ray (stated as a theorem in X26, for reduced images); a surface C + nC stable under a translation of order 3.
4. Is sq(3 + 2ω) (degree 7,560 on a genus-three Jacobian square) effective by any cycle? It is not a sum of images.
5. W = 18 at m = 4: groups of order 18 with split algebra; or a proof that 27 is least.
6. Rank 6 over Z[ω]: Feit's list in rank 7 re-checked; determinant 3 with discriminant (O/√−3)²; determinant at least 4; the full tree after quotienting by the automorphisms of K10.
