> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x27).

# Every-order rank bounds for restricted proof systems

A rank test for a fixed order cannot settle an every-order claim. The witness must either work simultaneously or be chosen after an arbitrary order has been fixed for the same input. We bring together the lifting steps, field assumptions and repairs to the selector count. A bound proved for a restricted certificate representation remains tied to that representation.

The paper has four parts. An opening review examines steps of the first proofs. The first note proves constant-rank lifting and the every-order bound for spread lifts (L1 to L6) and computes a smallest case (L7). The second note sets the result against prior work and proves it over every field (P1 to P4, L6′). The last part gives the proofs of record.

## Opening review. Reading the every-order lower bound

This review, of 21 December 2026, covers specific steps of the restricted roABP-IPS_LIN argument of the two notes that follow. Credit for the construction stays with those notes. There is no general P versus NP conclusion or priority claim.

The review was written on the first wording of L1–L6 (first note) and of P3 and L6′ (second note). Some of the steps it quotes have since been corrected where they stand; the head of each note says which.

## Keep the stated exponential bound

In L6 the inequality δn ≥ (δ/(1−ε)) n′ has the wrong direction when n′ > (1−ε)n. The argument can keep its stated threshold. After the matchings in L3, **enlarge J to exactly ⌊εn⌋ gadgets before choosing the robust restriction**. Discarding extra matches preserves injectivity and alignment on the remaining positions. Robustness holds for this larger J. Take n′ = n − ⌊εn⌋, so δn/n′ tends to a = δ/(1−ε). The strict inequality ln r > H(a)/a implies a > 1/(r+1), since H(a) ≥ −a ln a for 0 < a ≤ 1. For large n the tail estimate applies with δn/n′, and

    ln B ≥ δn ln r − n′H(δn/n′) = n[δ ln r − (1−ε)H(a)] + o(n).

Round the required degree up or use the real threshold in the binomial event. The positive margin absorbs rounding. Apply this in L6′ as well. If one leaves J unchanged, the simpler sufficient hypothesis is ln r > H(δ)/δ, since xH(δn/x) increases in x for x > δn. The full-selector variant uses O(n log n) variables and gives an exponent linear in the number n of base variables.

## Make each selector guard a single clause

Let b = ⌈log₂(Δ+2)⌉. Quantify over all raw b-bit strings at each position, with list indices even for repeated neighbors and unused strings decoded as constant zero. The guard against a particular raw string is the disjunction of the b bit mismatches. Use decoded values only to decide the pool literals, impossible inputs and tautologies. There is exactly one surviving pattern per base clause under fixed selectors. The clause count is at most m·2^(2tkb)·4^(tk), with width at most 2tk(b+1). This is linear size for fixed parameters and polynomial with full selectors. The former count applies literally if Δ+2 is a power of two. One may increase Δ to the next 2^b−2.

## Supply the robustness details without a near-one threshold

Use independent uniformly signed width-three clauses with three distinct variables. For constant Δ > ln 2 / ln(8/7), the expected number of satisfying assignments is at most 2^n(7/8)^⌈Δn⌉. For 0 < η < β < 1, a boundary failure on t clauses uses at most a·t variables, where a = (3+β)/2 < 2, by counting incidences. For k = ⌊at⌋ the union bound is

    choose(⌈Δn⌉,t) choose(n,k) (k/n)^(3t) ≤ [C(Δ,β)(t/n)^(2−a)]^t.

Choose γ small. Sum up to √n using a vanishing geometric ratio and from √n to γn using a ratio bounded below one. Thus boundary expansion holds with high probability up to s = ⌊γn⌋.

For |J| ≤ ηs/4 start with S empty and U = J ∪ N(S). While a nonempty set T of at most ⌊s/2⌋ remaining clauses has |∂T ∖ U| < (β−η)|T|, add T to S and update U. Every boundary variable outside J in S ∪ T either was a boundary variable of S outside J or belongs to ∂T ∖ U. Hence for nonempty accumulated S, |∂S ∖ J| < (β−η)|S|. Inductively each new union has size at most 3s/4, so expansion gives η|S| < |J| and restores |S| ≤ s/4. The process ends. Peel, satisfy and restrict as in P3. Deleting satisfied clauses retains the required boundary expansion.

[Mikša and Nordström, Theorem 4.2, p. 16](https://arxiv.org/pdf/1505.01358#page=16) gives PC degree strictly above (β−η)⌊s/2⌋/2 for this remaining CNF, including shortened clauses. One may take ε = ηγ/8 and δ = (β−η)γ/8 for all sufficiently large n. These choices absorb rounding. The combinatorial event and the restriction work simultaneously over all fields.

These changes address the indicated steps. An independent reading of the full lower bound and a separate prior-work comparison are still warranted.

## First note. The next rung: constant-rank lifting and spread gadgets, for every variable order

Written on 21 December 2026. Tags: proved, computed, conjecture, idea, fixed.

An earlier note of this project, called the rank-measure note below, proved that the coefficient tuple of an IPS_LIN certificate obeys Razborov's rank measure across a fixed cut (M1). It identified the placeholder-last rank with a span-program dimension (M2), computed n^{Θ(NS)} for lifted CNFs (M3), and placed this on a family that is hard for Cutting Planes (M4). It ended at the **order obstruction**: if an order reads each gadget block contiguously, every cut bound fails. The rank-measure note is not published. Of its results only M1 is used in the proofs below, and M1 is stated next with its proof. The present note climbs that rung and records what the public literature already has.

**M1 (rank measure).** proved. Split the variables of a CNF between Alice and Bob. The falsifying set of a clause c is then a rectangle R_c. Let (g_c) be an IPS_LIN certificate, and let G_c be the evaluation matrix of g_c on the cube across this split. Then for every matrix A on the cube across the same split, over the same field,

  Σ_c rank G_c ≥ rank A / max_c rank(A|R_c),

where A|R_c is A with the entries outside R_c set to zero.

*Proof.* On the cube the certificate identity reads Σ_c 1_{R_c} ∘ G_c = J, with ∘ the entrywise product and J the all-ones matrix. So A = A ∘ J = Σ_c (A|R_c) ∘ G_c. The rank of an entrywise product is at most the product of the ranks, because (A|R_c) ∘ G_c is a submatrix of the Kronecker product (A|R_c) ⊗ G_c. Hence rank A ≤ Σ_c rank(A|R_c)·rank G_c ≤ max_c rank(A|R_c) · Σ_c rank G_c. ∎

**How this part stands.** L1 to L7 are stated below as first written. The proofs of L2, L3 and L5 printed here are first versions, and the proof of L6 rests on them; the proofs of record are in the last part of this paper ("The every-order lower bound, repaired"), whose table "What changes" lists where the first versions fall short: the restriction step of L2, the bound of L3 and the constants of L5. Three passages are corrected where they stand: the proof of Lemma 1.1, the definition and size of the spread lift in §2, and the exponent step in the proof of Theorem L6. The first wordings of these passages, which the opening review and the last part discuss, are therefore no longer printed here.

## 0. Summary

| # | Statement | Tag |
|---|---|---|
| P0 | **Prior work.** Hakoniemi, Limaye and Tzameret, *Hard CNF Instances for Ideal Proof Systems* (arXiv 2605.04544, 6 May 2026), prove 2^{N^{Ω(1)}} lower bounds for roABP-IPS_LIN refutations of a CNF family, in every variable order and over every field. Their tools are span-program feasible interpolation (Pudlák–Sgall), monotone span program lower bounds for GEN, and a selector lift. Their §1.4 credits Sokolov with lifting Nullstellensatz degree to fixed-order roABP-IPS_LIN lower bounds via Pitassi–Robere; their §4 then handles every order. So M2–M4 of the rank-measure note and the "every order" rung are, in substance, theirs. | fixed |
| L1 | **Constant-rank lifting.** Suppose NS_F(C) = D and the gadget g is 1-free of rank r (the all-ones vector lies in neither its column space nor its row space). Then every IPS_LIN certificate of C⋄g has Σ_c rank G_c ≥ B(n, D, r) := r^n / Σ_{s=0}^{n−D} C(n, s) r^s. If D ≥ δn and δ ≥ 1/(r + 1), then B ≥ exp(n(δ ln r − H(δ))), with H the natural-log entropy. So r > e^{H(δ)/δ} (about e/δ) already gives 2^{Ω(n)}. M3 of the rank-measure note needed r ≥ 2n. | proved |
| L2 | **Spread lift.** Gadget input positions choose their bits from a common pool through selector variables, along a bipartite selector graph Γ; inactive gadgets can be switched to constants. Restricting the selectors gives back C ⋄ g (C partly restricted) with Alice's bits in any prescribed set of pool bits. | proved |
| L3 | **Every order.** Suppose Γ is ε-cut-matchable, C is (ε, δ)-robust (a partial assignment to any εn variables can be chosen to keep NS degree ≥ δn), and g is symmetric, 1-free, of rank r. Then every roABP-IPS_LIN refutation of the spread lift, in every variable order, has total width ≥ B(n′, δn, r) with n′ ≥ (1 − ε)n. | proved |
| L4 | Random selector graphs with constant degree Δ ≥ 40t/ε are ε-cut-matchable with high probability. | proved |
| L5 | Tseitin on a d-regular edge-expander is (ε, δ)-robust over every field of characteristic ≠ 2, for some constants ε, δ > 0 that depend on d and the expansion. | proved (uses the lower bound of Theorem P*, which is from a note that is not published; see §5) |
| L6 | **Main theorem.** Over every field of characteristic ≠ 2 there are CNFs of size O(N) and constant width, in N variables, whose roABP-IPS_LIN refutations need size 2^{Ω(N)} in every variable order. They are spread lifts of Tseitin on expanders with constant-rank gadgets and random constant-degree selectors. With full selectors (Δ = pool size) the construction is explicit, of polynomial size, with lower bound 2^{Ω(N/log N)}. | proved |
| L7 | Smallest case. Tseitin(K4) has NS degree 5 (n = 6). Lifted by h_3 (t = 2, r = 3), rank A = 3997 = Σ_{S ∈ supp p̂} 3^{\|S\|}, max_c rank(A\|R_c) = 7, so the M1 bound is 571; the closed form B(6, 5, 3) = 38.4. The lifted CNF has 7192 clauses. Smallest cut-matchable selector graphs: see §6. | computed |

**Where L6 differs from P0.** P0's bound is 2^{N^{Ω(1)}}, with a cubic-size selector lift and a consistency gadget. L6 gives a truly exponential 2^{Ω(N)} for CNFs of linear size. Its selector is local (each position chooses among Δ = O(1) pool bits), it needs no consistency gadget, and its base formula is any NS-hard robust CNF, through constant-rank gadgets. Whether 2^{Ω(N)} for a linear-size CNF is already in P0 or its follow-ups has to be settled against the full text; §1 of the second note reads the full text of P0. The parts of P0 read for this note are its §1, §1.4 and the statements of its Theorems 14 and 18.

## 1. Constant-rank lifting (L1)

C is an unsatisfiable CNF on z_1, …, z_n, and NS_F(C) is its Nullstellensatz degree over the field F. The gadget is g: X × Y → {0,1} with X = Y = {0,1}^t. Alice holds x ∈ X^n, Bob holds y ∈ Y^n, and z_i = g(x_i, y_i). For a multilinear p, p̂(S) is the coefficient of ∏\_{i∈S} z\_i, and p∘g^n is the pattern matrix [p(g(x_1, y_1), …, g(x_n, y_n))]. C⋄g has one clause for every clause C_i of C and every pair (α, β) of gadget inputs on vars(C_i) that falsifies C_i. Its falsifying set is the rectangle R = {x_{vars} = α} × {y_{vars} = β}.

**Definition.** g is **1-free** if span(1) ∩ col(g) = 0 and span(1) ∩ row(g) = 0.

- h_r, the (r + 1)×(r + 1) identity with its last 1 deleted, is 1-free of rank r over every field. Pad it to 2^t × 2^t with zero rows and columns, t = ⌈log₂(r + 1)⌉: g(a, b) = [a = b ∈ [r]].
- The inner product IP_m over a field of characteristic ≠ 2 is 1-free of rank 2^m − 1. Its matrix is (J − H)/2 with H the ±1 Hadamard matrix. A combination Σ_{y≠0} c_y (h_0 − h_y) equals h_0 = 1 only if every c_y = 0, because the h_y are independent.

**Lemma 1.1 (rank of a pattern matrix).** proved. For a 1-free g of rank r and a multilinear q with 0/1-basis coefficients q̂(S), rank(q∘g^n) = Σ_{S : q̂(S) ≠ 0} r^{|S|}. This is Pitassi–Robere's Theorem 1.2, proved here directly.

*Proof.*

- q∘g^n = Σ_S q̂(S) ⊗_{i=1}^n M_i^S, with M_i^S = g for i ∈ S and J for i ∉ S.
- span(1) and col(g) are independent subspaces. Expanding (span(1) ⊕ col(g))^{⊗n}, the subspaces ⊗_i col(M_i^S), taken over all S together, form a direct sum; the same holds for row spaces.
- A sum of matrices whose column spaces form a direct sum and whose row spaces form a direct sum has rank equal to the sum of the ranks. To see this, write each term as a product P_S Q_S of two factors of full rank. The sum is then the product of the block row (P_S)_S, whose columns are independent, and the block column (Q_S)_S, whose rows are independent. Independence in pairs would not be enough for three or more terms. Each term has rank r^{|S|}. ∎

**Theorem L1.** proved. Let D = NS_F(C) and let g be 1-free of rank r over F. Every IPS_LIN certificate (g_c) of C⋄g satisfies

  Σ_c rank G_c ≥ B(n, D, r) = r^n / Σ_{s=0}^{n−D} C(n, s) r^s.

If D ≥ δn with δ ≥ 1/(r + 1), then B(n, D, r) ≥ exp(n(δ ln r − H(δ))), where H(δ) = −δ ln δ − (1 − δ) ln(1 − δ).

*Proof.*

- **The witness.** There is a multilinear p with deg p = n and deg(p|π) ≤ n − D for the falsifying assignment π of every clause of C. Over every field this is Pitassi–Robere's Theorem 3.5. Over characteristic ≠ 2 the rank-measure note also checks the duality directly; that check is not reproduced here.
- **A and its restrictions.** Put A = p∘g^n. By Lemma 1.1, rank A ≥ r^n, since p̂([n]) ≠ 0. On a lifted clause's rectangle, the k clause gadgets are fixed to π. So A|R_c is the pattern matrix of p|π on the other n − k gadgets, padded with zeros, and its rank is ≤ Σ_{s ≤ n−D} C(n − k, s) r^s ≤ Σ_{s ≤ n−D} C(n, s) r^s.
- **The bound.** M1 gives the first claim.
- **The estimate.** Put q = r/(r + 1). Then Σ_{s ≤ n−D} C(n, s) r^s = (r + 1)^n P[Bin(n, 1 − q) ≥ D]. When δ ≥ 1 − q = 1/(r + 1), Chernoff gives P ≤ exp(−n KL(δ ‖ 1/(r + 1))). So B ≥ exp(n[ln q + KL(δ ‖ 1/(r + 1))]), and ln q + KL(δ ‖ 1/(r + 1)) = δ ln r − H(δ) by direct expansion. ∎

So gadgets of constant size suffice once the NS degree is linear. This removes the r ≥ 2n of M3 in the rank-measure note and keeps the lifted formula at size O(m·4^{tk}).

## 2. The spread lift (L2)

**Data.**

- C on z_1, …, z_n with m clauses of width ≤ k.
- A symmetric 1-free gadget g on {0,1}^t × {0,1}^t that takes both values on constant inputs. For h_r: g(0^t, 0^t) = 1 and g(1^t, 1^t) = 0.
- **Positions** p = (i, side, j) with i ∈ [n], side ∈ {A, B}, j ∈ [t]: 2nt of them.
- A **pool** of N bits w_1, …, w_N.
- A bipartite **selector graph** Γ: each position p has a list Γ(p) of Δ pool indices. Its selector s_p ranges over Γ(p) ∪ {⊥0, ⊥1}, encoded in b = ⌈log₂(Δ + 2)⌉ bits s_{p,1}, …, s_{p,b}, with surplus codes meaning ⊥0.

**Semantics.** The value of position p is b_p = w_{s_p}, or the constant if s_p ∈ {⊥0, ⊥1}. Then z_i = g(b_{(i,A,·)}, b_{(i,B,·)}).

**The CNF F = Spread(C, g, Γ).** For every clause C_l of C, every selector pattern σ on the 2tk positions of its gadgets, given as one raw b-bit code σ_p for each position, and every gadget input (α, β) on those positions that falsifies C_l, take the clause

  ⋁\_p ⋁\_{ν ∈ [b]} [s\_{p,ν} ≠ σ\_{p,ν}] ∨ ⋁\_{p : σ\_p decodes to a pool bit w\_q} [w\_q ≠ (α, β)\_p].

Drop it if it is a tautology: a pool bit required with two values, or a constant position whose constant differs from (α, β)_p. The guard at a position p is the disjunction of the b bit mismatches with the raw code σ_p. It has to be taken over raw codes: a constant has several codes (⊥0 has every surplus code), so "s_p does not decode to σ_p" is in general not a disjunction of literals.

- **Size and width.** Size ≤ m · 2^{2tkb} · 4^{tk}, width ≤ 2tk(b + 1). Since 2^b ≤ 2Δ + 3, the size is at most m · (2Δ + 3)^{2tk} · 4^{tk}, and the bound is m · (Δ + 2)^{2tk} · 4^{tk} when Δ + 2 is a power of two.
- **Unsatisfiable.** Under any total assignment, the selectors and the pool determine z, some C_l is false at z, and the clause for (C_l, the actual σ, the actual (α, β)) is false.

**Lemma L2 (restriction).** proved. Let I ⊆ [n], and suppose the positions of the gadgets in I are injectively assigned pool bits, with the A-positions of each i ∈ I in a set 𝐋 and its B-positions in the complementary set 𝐑 (or the reverse, per gadget). Let ρ_J be an assignment to the variables z_j, j ∉ I. Let ρ set the selectors of I to these pool bits, set the selectors outside I to constants realising ρ_J, and set unused pool bits to 0. Then F|ρ is (C|ρ_J)⋄g on the gadgets in I, with Alice's bits in 𝐋 and Bob's in 𝐑.

*Proof.*

- A clause whose pattern σ disagrees with the codes set by ρ contains a true literal s_{p,ν} ≠ σ_{p,ν} and disappears.
- For the matching pattern, every literal on a constant position is false if the constant agrees with (α, β) and true otherwise. So the clause survives exactly when (α, β) on the positions of J realises ρ_J.
- What remains is, for each C_l and each (α_I, β_I) falsifying C_l|ρ_J, the lifted clause on the selected pool bits.
- A gadget whose orientation is reversed reads (Bob, Alice); since g is symmetric this is the same gadget with the roles named the other way. ∎

## 3. Every order (L3)

**Definitions.**

- Γ is **ε-cut-matchable** if for every L ⊆ [N] with |L| = ⌊N/2⌋ there are matchings of all but at most εn/2 A-positions into L, and of all but at most εn/2 B-positions into R = [N] ∖ L, both along Γ.
- C is **(ε, δ)-robust** over F if for every J ⊆ [n] with |J| ≤ εn some ρ_J ∈ {0,1}^J has NS_F(C|ρ_J) ≥ δn.

**Theorem L3.** proved. Let Γ be ε-cut-matchable, C (ε, δ)-robust over F, and g symmetric, 1-free, of rank r over F. Let π be any order of all the variables of F (pool and selectors), and let (g_c) be an roABP-IPS_LIN refutation in the order π. Then

  Σ_c width(g_c) ≥ B(n′, δn, r),  for some n′ with (1 − ε)n ≤ n′ ≤ n.

*Proof.*

- **The cut.** Let L be the first ⌊N/2⌋ pool bits in the order π. Take the two matchings of the definition. Let I be the set of gadgets whose 2t positions are all matched, and J = [n] ∖ I, so |J| ≤ εn.
- **The restriction.** Choose ρ_J by robustness and build ρ as in Lemma L2. Then F|ρ = (C|ρ_J)⋄g on n′ = |I| gadgets, with Alice's bits in L, and NS(C|ρ_J) ≥ δn. Variables of C|ρ_J that occur in no clause are harmless.
- **Restricting the refutation.** Substituting constants for variables keeps roABPs read-once in the induced order and does not increase width. The certificate identity restricts to a certificate of F|ρ, the h_i-terms vanish on the cube, and clauses satisfied by ρ drop out. Multilinearising the edge labels keeps the width and changes nothing on the cube.
- **The cut in the induced order.** After ρ only pool bits remain, and every bit of L precedes every bit of R in π. The evaluation matrix of each g_c|ρ across (L, R) has rank ≤ width(g_c) (Nisan).
- **The bound.** Theorem L1 for C|ρ_J on n′ variables, with D ≥ δn, gives Σ_c rank ≥ B(n′, δn, r). ∎

If the definition in use is the single roABP for Σ_c y_c g_c with placeholders y anywhere in the order, set y_c = 1 and the other placeholders to 0. Each g_c then has width ≤ the total width, so the bound holds divided by the number of clauses, which is O(N).

## 4. Cut-matchable selector graphs (L4)

**Lemma L4.** proved. Let the pool have N = 8nt bits, and let each position choose Δ pool bits independently and uniformly. If Δ ≥ 40t/ε, then Γ is ε-cut-matchable with probability 1 − 2^{−Ω(n)}.

*Proof.*

- Fix L with |L| = N/2. By König–Ore, A-positions fail to match into L in more than εn/2 places only if some set S of A-positions has |S| − |Γ(S) ∩ L| > εn/2.
- Then |S| > εn/2, and all Δ|S| choices of S land in R ∪ T for a set T ⊆ L with |T| < |S| ≤ nt. That set has fewer than N/2 + nt = 5N/8 elements.
- For fixed (L, S, T) this has probability ≤ (5/8)^{Δ|S|}.
- A union bound over L, S, T (at most 2^N · 2^{nt} · 2^{N/2} = 2^{13nt} choices) and over |S| ≥ εn/2 gives failure probability ≤ nt · 2^{13nt} · (5/8)^{Δεn/2}. This is 2^{−Ω(n)} when Δε log₂(8/5)/2 > 13t, which holds for Δ ≥ 40t/ε.
- B-positions into R are the same. ∎

Explicit lossless expanders or dispersers can replace the random graph. With Δ = N (full selectors), Γ is trivially 0-cut-matchable once N ≥ 2nt, and fully explicit.

## 5. Robust base formulas and the main theorem (L5, L6)

**Lemma L5.** proved. Let H be a d-regular graph on V with edge expansion h: |δ_H(W)| ≥ h·min(|W|, |V ∖ W|). Let C = Tseitin(H) as a CNF (n = d|V|/2 edge variables, odd total charge), over a field of characteristic ≠ 2. Then for ε < h/(3d) and δ = (h/6 − εd/2)/d, C is (ε, δ)-robust.

*Proof.*

- **A giant component.** Fix J with |J| ≤ εn. If every component of H − J had fewer than |V|/2 vertices, some union W of components would have |V|/3 ≤ |W| ≤ 2|V|/3 and δ_H(W) ⊆ J. Then h|V|/3 ≤ εd|V|/2, a contradiction. Let U be the giant component.
- **Moving the charge.** Fixing an edge of J to 1 flips the charges at its two ends. Contract the components of H − J. The edges of J connect them, since H is connected, and a spanning tree of the contracted graph rooted at U lets ρ_J push every odd charge into U. Every other component then has even charge and is satisfiable.
- **Restricting to U.** NS(C|ρ_J) ≥ NS(Tseitin(H[U] − J)): restrict any refutation by satisfying assignments of the other components.
- **Width of U.** Every carving of U has an edge splitting U into parts of size ≥ |U|/3. Such a part W ⊆ U has |δ_{H−J}(W)| ≥ |δ_H(W)| − |J| ≥ h|V|/6 − εd|V|/2. So cw(U) ≥ (h/6 − εd/2)|V|.
- **Degree.** Theorem P* gives PC ≥ ⌊cw/2⌋ + 1, where PC is the polynomial calculus degree of Tseitin in the ±1 encoding over a field of characteristic ≠ 2 and cw is the carving width. Theorem P* is from an earlier note of this project that is not published, and it is not proved in this paper; its lower bound quotes the duality between branch width and tangles (Robertson–Seymour; Geelen–Gerards–Whittle). The ±1 and 0/1 encodings and the CNF form of the parity constraints change degree by at most O(d). NS ≥ PC. ∎

The last step loses an additive O(d) that the stated δ does not absorb, so the proof above gives NS(C|ρ_J) ≥ δn − O(d) and not δn. The lemma holds as stated once |V| ≥ 6: §4 of the last part proves robustness for every ε < h/(2d) with the larger δ = h/(2d) − ε − h/(2n), by a cut bound that needs neither the carving step nor a change of encoding.

**Theorem L6.** proved. Fix a field F of characteristic ≠ 2, d ≥ 3 and a d-regular expander family H_n. Take ε, δ from L5, r = 2^t − 1 > e^{H(δ/(1−ε))·(1−ε)/δ}, g = h_r, and Γ from L4 with Δ = ⌈40t/ε⌉. Then F_n = Spread(Tseitin(H_n), g, Γ) is a CNF with:

- O(n) clauses of constant width and O(n) variables;
- every roABP-IPS_LIN refutation over F, in every variable order, has size ≥ 2^{Ω(n)}.

With full selectors (Δ = N) the construction is explicit, with poly(n) clauses of width O(log n) and the same 2^{Ω(n)} bound.

*Proof.* Combine L3, L4 and L5. Size: m = |V|·2^{d−1} clauses of Tseitin, times 2^{2tdb} · 4^{td} = O(1), with b = ⌈log₂(Δ + 2)⌉. For the exponent, in the proof of L3 enlarge J to exactly ⌊εn⌋ gadgets before choosing ρ_J; discarding matches keeps the remaining ones injective and on the right sides. Then n′ = n − ⌊εn⌋, and the entropy estimate of §3 of the last part gives ln B(n′, ⌈δn⌉, r) ≥ n[δ ln r − (1 − ε)H(a)] − O(ln n) with a = δ/(1 − ε). The coefficient of n is positive by the choice of r. Without enlarging J, L3 gives only n′ ≥ (1 − ε)n, and the estimate would need the stronger hypothesis ln r > H(δ)/δ. ∎

Over every field, replace Tseitin by a random 3-CNF. Its NS degree is linear over every field (Ben-Sasson–Impagliazzo, Alekhnovich–Razborov). The standard closure argument for boundary expanders shows it is robust under restrictions of εn variables. idea (this case is not written out here).

## 6. Smallest cases (L7)

A program computed the following for the smallest case. The program is not published.

- C = Tseitin(K4) as a CNF: 6 edge variables, 16 clauses of width 3, charge at vertex 0.
- NS degree over F_1000003: **5**. The dual witness w gives p = w·χ_{[6]} with deg p = 6 and 51 monomials; on clause restrictions, deg(p|π) ∈ {−1, 0, 1}, at most n − D = 1 (it is −1 for six of the 16 clauses, 0 for one and 1 for nine).
- Gadget h_3 (t = 2, rank 3): rank A = **3997**, which equals Σ_{S ∈ supp p̂} 3^{|S|} (Lemma 1.1, checked).
- max over the 16 clause patterns of rank(A|R_c) = **7**. M1 gives Σ_c rank G_c ≥ 3997/7 = **571**. The closed form of L1 gives B(6, 5, 3) = 729/19 = 38.4.
- The lifted CNF C⋄h_3 has 7192 clauses.

The program `cutmatch.py`, published with this paper in the folder `files` together with its output `cutmatch.txt`, draws random selector graphs, in which each position gets Δ distinct pool bits. It goes through all balanced cuts of the pool and matches A-positions into the first half and B-positions into the second. The table gives the worst-cut number of fully matched gadgets, best of 5 random graphs:

| n, t, N | Δ = 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| 2, 1, 8 | 1/2 | 1/2 | **2/2** | | | |
| 3, 1, 12 | 1/3 | 1/3 | 2/3 | 2/3 | **3/3** | |
| 4, 1, 16 | 0/4 | 1/4 | 2/4 | 2/4 | 3/4 | 3/4 |
| 2, 2, 16 | 0/2 | 0/2 | 0/2 | 1/2 | 1/2 | 1/2 |

At these sizes full activity (ε = 0) needs Δ ≈ N/2. The point of L3 is that a constant fraction ε of inactive gadgets is allowed, and Δ = O(t/ε) then suffices as n → ∞.

## 7. On the ladder

- Rung 3 (many axioms, every order, roABP-IPS_LIN for CNFs) is **proved**: P0 publicly for GEN-based CNFs; L6 here for linear-size spread lifts of Tseitin, with 2^{Ω(N)}.
- Rung 4 (random cuts, multilinear-formula IPS) is open. Its earlier form, Raz's random-partition rank method applied to the single summed axiom 1/P, is closed for all local systems. That result (H5) is from a companion note that is not published, and it is not proved here. Its new form is M1 under random partitions of spread lifts.
  - **idea.** A random partition of the pool splits each gadget's positions at random. If, for a random partition, the selectors can still be restricted so that Ω(n) gadgets have Alice's bits on one side, then L1 gives Σ_c rank ≥ 2^{Ω(n)} across a random cut. That is relative rank 2^{−N/2 + Ω(n)}, which is not enough for Raz unless n is close to N/(2t). The open problem is a spread lift whose restricted rank stays within 2^{N^ε} of full under random partitions.

## Second note. Rung 3 over every field, and the comparison with Hakoniemi–Limaye–Tzameret

Written on 21 December 2026. Tags: proved, computed, conjecture, idea, fixed.

Theorem L6 of the first note (§5 there) gave CNFs of size O(N) and constant width with roABP-IPS_LIN refutation size 2^{Ω(N)} in every variable order, over fields of characteristic ≠ 2, from spread lifts of Tseitin on expanders. This note reads the public preprint in full, sets L6 against it, and proves the version over every field with random 3-CNF as the base (Theorem L6′).

**How this part stands.** Lemma P3 and Theorem L6′ are stated below as first written. The proof of P3 printed here is a first version, and the proof of L6′ rests on it; the proofs of record are in §§6 and 7 of the last part of this paper. Two passages are corrected where they stand: the last step of the proof of L6′ and the remark on characteristic 2 after it. The first wording of that remark, quoted in §8 of the last part, is therefore no longer printed here.

## 0. Summary

| # | Statement | Tag |
|---|---|---|
| P1 | **The public result, from its full text.** Hakoniemi, Limaye, Tzameret, *Hard CNF Instances for Ideal Proof Systems*, arXiv 2605.04544 (6 May 2026), Theorem 18: the CNF Ψ = Φ₁ ∧ Φ₂ needs roABP-IPS_LIN refutations of width 2^{N^{Ω(1)}} in every variable order, over every field. N is the number of v̄ variables; there are O(M·N³) selector variables (M = clauses of the base); Φ₂ has "at least one" clauses of length Θ(N³) and Θ(M N⁶) binary at-most-one clauses, plus incompatibility clauses. The method is span-program feasible interpolation (Pudlák–Sgall) with a GEN-based base formula. | fixed (prior work, read) |
| P2 | **Against L6.** L6 has O(N) variables, O(N) clauses, constant width, and 2^{Ω(N)} (truly exponential in the total size); HLT have 2^{V^{Ω(1)}} in the total number V of variables, with clauses of width Θ(N³). L6's method is different: the rank measure M1, constant-rank lifting of NS degree (L1), and spread selectors on cut-matchable graphs (L3, L4). HLT's §1.4 credits Sokolov with lifting NS degree to fixed-order roABP-IPS_LIN; L1 is a constant-gadget version of that step, and L3 is our every-order step. HLT's Proposition 20 (Tseitin has polynomial-width roABP refutations in every order) shows the 1-free gadget is necessary: without it the base is easy. | proved (L6); comparison |
| P3 | **Robustness of random 3-CNF over every field.** W.h.p. a random 3-CNF with Δn clauses (Δ a large constant) is (ε, δ)-robust over every field F: for every J with \|J\| ≤ εn some ρ_J gives NS_F(C\|ρ_J) ≥ δn. | proved (from Alekhnovich–Razborov's expansion criterion and the standard closure) |
| L6′ | **Rung 3 over every field.** For every field F there are CNFs of size O(N) and constant width whose roABP-IPS_LIN refutations over F need size 2^{Ω(N)} in every variable order: spread lifts of random 3-CNFs by h_r with random constant-degree selectors. The same family works for all fields at once. | proved |
| P4 | HLT's open problem (their §1.3) is CNF lower bounds for multilinear-formula IPS and for constant-depth IPS with low individual degree. Two results of a companion note bear on the first and settle no part of it; they are not proved in this paper (see X29, *Depth-three bounds and dense lifts*). R3 is a limit on one method: a restriction followed by a cut-rank bound reaches near-full rank only if almost quadratically many clauses survive. R5 is conditional: the multilinear depth-three fragment is reached from a base family with NS degree at least (1/2 + γ)n for some γ > 0, and the existence of such a family is a conjecture there. Prior work to set beside any depth-three bound for CNFs: Elbaz, Govindasamy, Lu and Tzameret, *Lower Bounds against the Ideal Proof System in Finite Fields*, arXiv 2506.17210, and Behera, Hansen, Limaye and Srinivasan, *Separation Results for Constant-Depth and Multilinear Ideal Proof Systems*, arXiv 2601.06299. | not proved here; see X29 |

## 1. What the public paper proves (P1)

Read from the arXiv HTML full text, 21 December 2026.

- **Theorem 1 / Theorem 18.** Ψ(ū, v̄) = Φ₁(ū, v̄) ∧ Φ₂(ū) requires roABP-IPS_LIN refutations of width 2^{N^{Ω(1)}} in any variable ordering, over any field.
- **Base (Theorem 14, Lemma 13).** A split 3-CNF φ₀(x̄, ȳ) ∧ φ₁(ȳ, z̄) built from GEN_n (monotone, in P, with monotone span program size 2^{n^{Ω(1)}} over every field by Robere–Pitassi–Rossman–Cook and Pitassi–Robere). It needs width 2^{N^{Ω(1)}} in every order that puts x̄ first.
- **Interpolation (Theorems 2, 9).** A width-w refutation with x̄ first gives a span program of size poly(w·|P₀|) for the interpolant, monotone when P₀ is monotone in z̄. This extends Pudlák–Sgall from NS degree to roABP size.
- **Selector lift (Definitions 15, 16).** One selector u_{C,i,j,k} for each base clause C and ordered triple of distinct indices; Φ₁ has the width-4 clauses ¬u ∨ (C on v_i, v_j, v_k). Φ₂ says exactly one selector per clause (one clause of length Θ(N³) and Θ(N⁶) binary clauses per base clause) and forbids incompatible pairs (selections whose union is not an injective partial map v̄ → x̄).
- **Every order (proof of Theorem 18).** Relabel by the induced order on v̄ and set the selectors accordingly; this satisfies Φ₂ and restricts Φ₁ to φ in the hard order.
- **Upper bounds (§5).** Tree-like PC is simulated (Proposition 19); Tseitin has poly(n)-width roABP-IPS_LIN refutations in every order, from Grigoriev's sparse ±1 Nullstellensatz refutation (Proposition 20); the functional pigeonhole principle has polynomial width in one order (Proposition 21).
- **Open problems (§1.3).** Hard CNFs for other IPS fragments with single-axiom lower bounds, named: multilinear-formula IPS and constant-depth IPS with low individual degree. They argue feasible interpolation is unrealistic for constant-depth IPS without degree bounds.
- No statement of Sokolov's lifting appears beyond the credit; no linear-size CNFs; no 2^{Ω(N)} bound; no random CNFs.

## 2. The comparison (P2)

| | HLT, Theorem 18 | this paper, L6 / L6′ |
|---|---|---|
| base | GEN-based split 3-CNF | any robust CNF of linear NS degree: Tseitin on expanders (char ≠ 2), random 3-CNF (every field) |
| lower-bound method | span-program feasible interpolation + monotone span program bounds for GEN | rank measure M1 + constant-rank lifting of NS degree through a 1-free gadget |
| every order | selector per (clause, triple), consistency gadget Φ₂ | selector per gadget position on a constant-degree cut-matchable graph, no consistency gadget |
| variables | N + O(M N³) | O(N) |
| clauses, width | poly, width up to Θ(N³) | O(N), constant width |
| bound | width 2^{N^{Ω(1)}} | size 2^{Ω(N)}, N = total number of variables |
| fields | every field | char ≠ 2 (L6), every field (L6′) |

Two remarks.

- **Why no consistency gadget is needed.** HLT's selectors must produce one global relabelling of the base variables, so they need Φ₂. In a spread lift each gadget position picks its pool bit independently; different positions may pick the same bit or leave bits unused, and the lower bound only needs that for every cut some restriction of the selectors produces an aligned lift on a constant fraction of the gadgets (L3). Inactive gadgets are switched to constants. This is what keeps the width constant and the size linear.
- **What the gadget does.** HLT's Proposition 20 shows that Tseitin alone is easy in every order. L1 lifts Tseitin's NS degree through h_r, which is 1-free (the all-ones vector is outside its row and column spaces). XOR is not 1-free and lifts nothing, as it must not: XOR-substituted Tseitin is again Tseitin.

## 3. Robustness of random 3-CNF over every field (P3)

**Notation.** C is a CNF on variables [n], G(C) its clause–variable incidence graph. For a set S of clauses, ∂S is the set of variables in exactly one clause of S. G(C) is an **(s, β)-boundary expander** if |∂S| ≥ β|S| for every set S of at most s clauses.

**Imported results.**

- (E) For every β < 1 and Δ there is γ > 0 such that a random 3-CNF with Δn clauses is a (γn, β)-boundary expander w.h.p. (standard first-moment count; Ben-Sasson–Wigderson, Chvátal–Szemerédi).
- (AR) Alekhnovich–Razborov (2003), in the form restated by Mikša–Nordström (2015): there is β₀ < 1 such that if G(C) is an (s, β)-boundary expander with β ≥ β₀, every PC refutation of the 3-CNF C over every field has degree ≥ c·s, for an absolute c > 0. NS degree ≥ PC degree. Random 3-CNF meets the hypothesis with β = 1 − o_Δ(1) (this is how its PC degree bound is obtained; BSI for characteristic ≠ 2, AR for characteristic 2).
- (Cl) Closure (Alekhnovich–Razborov; Ben-Sasson–Wigderson): if G(C) is an (s, β)-boundary expander, η > 0, and J is a set of variables with |J| ≤ ηs/4, there is a set S = Cl(J) of at most 2|J|/η clauses such that deleting the clauses of S and the variables of U = J ∪ N(S) leaves an (s/2, β − η)-boundary expander on the remaining clauses and variables.

The only thing used about (AR) below is that its hypothesis is a boundary-expansion property, which passes to every subset of clauses and survives the closure with a loss η.

**Lemma P3.** proved, from (E), (AR), (Cl). Fix η > 0 and β < 1 with β − η ≥ β₀, then γ from (E), and put s = γn, ε = ηγ/4, δ = cγ/2. W.h.p. a random 3-CNF C with Δn clauses has: for every J with |J| ≤ εn there is ρ_J with NS_F(C|ρ_J) ≥ δn, for every field F.

*Proof.*

- **Satisfy the closure.** Let S = Cl(J) and U = J ∪ N(S). Every nonempty S′ ⊆ S has a clause with a variable unique to it in S′ (boundary expansion with |S′| ≤ s). Peel: pick such a clause and such a variable, set the variable to satisfy the clause, remove the clause, repeat. The chosen variables are distinct, so this defines a partial assignment on U (extend arbitrarily on the rest of U) that satisfies every clause of S. Call it ρ′, and let ρ_J be its restriction to J.
- **What remains.** Clauses of S are satisfied by ρ′. A clause outside S loses its variables in U: it is satisfied, or it becomes a clause on its remaining variables. So the clause–variable graph of C|ρ′ is obtained from the graph of (Cl) by deleting some clauses; boundary expansion passes to subsets of clauses, so G(C|ρ′) is an (s/2, β − η)-boundary expander.
- **Unsatisfiable.** If C|ρ′ had a satisfying assignment τ, then ρ′ ∪ τ would satisfy C.
- **Degree.** By (AR), PC_F(C|ρ′) ≥ c·s/2 = δn. Since ρ′ extends ρ_J, any NS refutation of C|ρ_J restricts to one of C|ρ′ of no larger degree. So NS_F(C|ρ_J) ≥ NS_F(C|ρ′) ≥ PC_F(C|ρ′) ≥ δn. ∎

The choice of ρ_J does not depend on F, so one restriction works for all fields at once.

The constants β₀ and c of (AR) are not fixed above, (Cl) is quoted and not proved, and s = γn is not rounded, so this proof determines ε and δ only up to those choices. §6 of the last part proves the lemma in full: by Mikša–Nordström, Theorem 4.2, every 0 < η < β < 1 will do, with s = ⌊γn⌋, ε = ηγ/8 and δ = (β − η)γ/8, and the closure is constructed there.

## 4. Rung 3 over every field (L6′)

**Theorem L6′.** proved. Let F be any field. Take C = a random 3-CNF on n variables with Δn clauses (Δ ≥ Δ₀ constant), the constants ε, δ of Lemma P3, t with r = 2^t − 1 > e^{H(δ/(1−ε))(1−ε)/δ}, the gadget h_r, and a random selector graph Γ with Δ_Γ = ⌈40t/ε⌉ (L4 of the first note). With high probability F_n = Spread(C, h_r, Γ) has:

- O(n) variables and O(n) clauses of constant width;
- every roABP-IPS_LIN refutation over F, in every variable order, has size ≥ 2^{Ω(n)}.

The same F_n works for every field simultaneously.

*Proof.* The proof of L6 in the first note uses four ingredients; check each over F.

- **L1 (constant-rank lifting)** holds over every field for a 1-free gadget. h_r is 1-free over every field: its column space is span(e_1, …, e_r) inside F^{2^t}, and the all-ones vector has nonzero entries outside it; the same for rows. Lemma 1.1 of the first note is field-free. The witness p with p̂([n]) ≠ 0 and deg(p|π_c) ≤ n − D for every clause is NS duality over F (Pitassi–Robere, Theorem 3.5, over every field).
- **L2 and L3** (restriction and the cut argument) are combinatorial and use only Nisan's characterisation of roABP width by cut rank, which holds over every field.
- **L4** (cut-matchable random selector graphs) is field-free.
- **Robustness** is Lemma P3 in place of L5.

Combine as in L6: for any order π, cut the pool at the middle of π, enlarge the set J of gadgets with an unmatched position to exactly ⌊εn⌋ gadgets, restrict the selectors by L3 and Lemma P3 to get (C|ρ_J) ⋄ h_r aligned on n′ = n − ⌊εn⌋ gadgets, and apply L1 with D ≥ δn. The exponent is positive by the entropy estimate of §3 of the last part. ∎

**Remark (the h_r rank is the only place a field could enter).** Over a field of characteristic 2 the inner-product gadget IP_m is still 1-free, but its rank is m, not 2^m − 1 (§8 of the last part). The gadget h_r has rank 2^t − 1 over every field. So characteristic 2 costs nothing once the base is random 3-CNF instead of Tseitin; Tseitin over F_2 has NS degree at most the maximum degree of the graph and cannot be the base there.

## 5. Where this sits

- Rung 3 (many axioms, every order, CNFs) now stands over every field with 2^{Ω(N)} for linear-size constant-width CNFs (L6′), beside HLT's 2^{N^{Ω(1)}} for their selector lift of GEN.
- HLT's first open target is multilinear-formula IPS. The companion note of row P4 (results R3 and R5, not proved in this paper; see X29) shows what any restriction-plus-cut-rank method needs there (R3: almost quadratic density) and reaches the depth-three fragment conditionally (R5: a base with NS > n/2).

## Last part. The every-order lower bound, repaired: L2, L3, L5, L6, P3, L6′ and the remark on characteristic 2

This part repairs the first note and the second note. Three sources were used. The first is the opening review printed at the start of this paper. The second is an independent review of both notes by a separate AI reader; it is not published, and it is called the independent review below. The third is Mikša–Nordström, arXiv 1505.01358, Theorem 4.2, whose statement was checked against the public text. The repairs come from these sources. The restatements and the proofs below are written out here. The restricted result is an roABP-IPS_LIN bound. It makes no claim about P versus NP and no claim of priority.

## 0. What changes

| item | old text | repaired | tag |
|---|---|---|---|
| L2, clause count | m·(Δ+2)^{2tk}·4^{tk}, one guard literal "s_p ≠ σ_p" per position | m·2^{2tkb}·4^{tk} with b = ⌈log₂(Δ+2)⌉, one guard per **raw** b-bit code. This is ≤ m(2Δ+3)^{2tk}4^{tk}, with equality to the old count when Δ+2 is a power of two. | fixed |
| L2, width | 2tk(⌈log₂(Δ+2)⌉+1) | 2tk(b+1), unchanged | — |
| L2, restriction | surviving words "realise ρ_J" on inactive gadgets | surviving words carry the **exact pinned input bits** (α_j, β_j) on inactive gadgets. Each falsifying input of C\|ρ_J has exactly one completion. | fixed |
| L3, the bound | B(n′, δn, r) for some n′ ∈ [(1−ε)n, n] | J is enlarged to exactly ⌊εn⌋ before ρ_J is chosen. The bound is B(n − ⌊εn⌋, ⌈δn⌉, r). Live clauses ≤ m4^{tk}, so the maximum width is W ≥ B/(m4^{tk}). | fixed |
| L6, hypothesis on r | r > exp(H(a)/a), a = δ/(1−ε) | unchanged; it is now actually proved | — |
| L6, exponent | asserted through δn ≥ (δ/(1−ε))n′, which is backwards | ln B ≥ n[δ ln r − (1−ε)H(a)] − O(ln n) | fixed |
| L5, robustness constants | ε < h/(3d), δ = (h/6 − εd/2)/d, plus an unspecified O(d) encoding loss | ε < h/(2d), δ = h/(2d) − ε − h/(2n). This is about 3 times larger, with no encoding loss. | proved (sharpened), given a degree lemma not proved in this paper; see §4 |
| P3 | (AR) with β near 1, ε = ηγ/4, δ = cγ/2 with c unspecified | Mikša–Nordström Theorem 4.2 for any 0 < η < β < 1: ε = ηγ/8, δ = (β−η)γ/8. Random 3-CNF needs only Δ_B > ln 2/ln(8/7) ≈ 5.19. | fixed |
| remark on characteristic 2 (second note, §4) | "over F₂ the inner-product gadget is not 1-free" | IP_m is still 1-free in characteristic 2, because of its zero row and column, but its rank there is m and not 2^m − 1. h_r is unaffected. | fixed |

The main statements stand: L6 (characteristic ≠ 2) and L6′ (every field). Linear-size, constant-width CNFs need roABP-IPS_LIN size 2^{Ω(N)} in every common variable order. Two things change. The clause-count constant grows by a factor of at most 2^{2tk}. The exponent is the corrected expression in the table.

## 1. Conventions

- C is an unsatisfiable CNF on z_1, …, z_n with m clauses on distinct variables, of width ≤ k. For a clause c, K_c is its variable set, π_c its unique falsifying assignment on K_c, and a_c its falsity indicator.
- **IPS_LIN, cube form.** The certificate (g_c) satisfies Σ_c a_c g_c = 1 on the Boolean cube. The Boolean-axiom terms vanish there, and only this identity is used.
- **Gadget.** g: {0,1}^t × {0,1}^t → {0,1} is **1-free** if the all-ones vector lies in neither its column space nor its row space. h_r(α, β) = [α = β ∈ [r]], with r = 2^t − 1 and the last string unused. It is 1-free of rank r over every field. It takes value 1 at (0^t, 0^t) and value 0 at (1^t, 1^t).
- **B(n, D, r)** = r^n / Σ_{s ≤ n−D} C(n, s) r^s.
- **L1** (first note, §1; the independent review re-proves it over every field) says this. If NS_F(C) ≥ D and g is 1-free of rank r over F, then every IPS_LIN certificate of C⋄g satisfies Σ_c rank G_c ≥ B(n, D, r). Here G_c is the evaluation matrix of g_c across Alice's and Bob's bits, and the sum runs over clause indices with multiplicity. The proof uses the row spaces of the pattern-matrix terms and their column spaces. Each family forms a joint direct sum, not only a pairwise-independent family.

## 2. The spread lift with raw selectors (L2, repaired)

**Data.**

- C as above, and a symmetric 1-free gadget g that takes both values on constant inputs.
- Positions p = (i, side, j), with i ∈ [n], side ∈ {A, B} and j ∈ [t]: 2nt of them.
- A pool of P bits w_1, …, w_P.
- A selector graph: each position p has a list γ_1(p), …, γ_Δ(p) of pool indices. Repetitions are allowed.
- Put b = ⌈log₂(Δ + 2)⌉. Position p has b selector bits s_p ∈ {0,1}^b.
- **Decoding.** Code i < Δ selects the slot γ_{i+1}(p). Code Δ is the constant 0, code Δ+1 is the constant 1, and every surplus code ≥ Δ+2 is the constant 0.
- The value at p is v_p: the selected pool bit, or the decoded constant. z_i = g(v_{(i,A,·)}, v_{(i,B,·)}).

**The CNF F = Spread(C, g, Γ).** For each base clause c, write Pos_c for the 2t|K_c| positions of its gadgets. For each raw tuple σ ∈ ({0,1}^b)^{Pos_c} and each word u ∈ {0,1}^{Pos_c}, keep (c, σ, u) when three conditions hold:

1. decoding u through g gives an assignment to K_c that falsifies c, namely π_c;
2. u_p equals the decoded constant at every p where σ_p decodes to a constant;
3. u_p = u_{p′} whenever σ_p and σ_{p′} decode to the same pool bit.

For each kept triple take the clause

  Cl(c, σ, u) = ⋁_{p ∈ Pos_c, β ∈ [b]} [s_{p,β} ≠ σ_{p,β}] ∨ ⋁_{p : σ_p selects w_q} [w_q ≠ u_p],

with repeated literals removed.

- **Size and width.** proved. There are at most m·2^{2tkb}·4^{tk} clauses, of width at most 2tk(b+1).
- **Unsatisfiable.** proved. Take any total assignment. Let c be a base clause falsified by the decoded z. The actual raw tuple and the actual word on Pos_c form a kept triple, and its clause is false.

Why raw codes are needed: a decoded constant (for example the constant 0) has several codes. "s_p does not decode to 0" is then not a disjunction of b literals, so the old one-literal guard was not a clause.

**Lemma L2 (restriction, repaired).** proved. Let I ⊆ [n] and J = [n] ∖ I, and let 𝐋, 𝐑 be disjoint sets of pool bits.

- Let π be an injective map from the positions of the gadgets in I to pool bits, with π(p) ∈ Γ(p), A-positions into 𝐋 and B-positions into 𝐑.
- Let ρ_J ∈ {0,1}^J. For each j ∈ J fix a **pinned input pair** (α_j, β_j) with g(α_j, β_j) = ρ_J(z_j).

Define ρ as follows:

- s_p is a code of a slot pointing to π(p), for p in an I-gadget;
- s_p is the constant code (Δ or Δ+1) of the pinned bit, for p in a J-gadget;
- every pool bit outside π(positions of I) is 0.

Then F|ρ, with clause indices retained, is (C|ρ_J)⋄g on the gadgets in I, with Alice's bits π(A-positions) ⊆ 𝐋 and Bob's bits π(B-positions) ⊆ 𝐑.

*Proof.*

- **Guards.** ρ fixes every selector bit, so Cl(c, σ, u) is satisfied unless σ is the actual raw tuple σ*_c. Exactly one tuple survives for each base clause.
- **Inactive positions.** For σ*_c, every position of a J-gadget decodes to its pinned constant. By condition 2 the words kept for σ*_c agree with the **exact pinned bits** on those positions. A word that realises ρ_J through other bits was never enumerated for σ*_c. So the inactive part of a surviving word is unique.
- **Which clauses survive.** With the J-part pinned, condition 1 says the gadget values falsify c. This holds iff ρ_J does not satisfy c and the I-part (α_I, β_I) falsifies c|ρ_J. Clauses of base clauses satisfied by ρ_J vanish.
- **Active positions.** π is injective, so condition 3 imposes nothing, and the pool literals are the distinct literals [w_{π(p)} ≠ (α_I, β_I)_p]. Bits set to 0 by ρ occur in no surviving clause.
- So each falsifying (α_I, β_I) of each live c|ρ_J gives exactly one surviving clause, namely its lifted clause. ∎

(Per-gadget orientation reversal, which needs g symmetric, is not used below.)

## 3. Every order (L3, repaired)

**Definitions** (unchanged).

- Γ is **ε-cut-matchable** if for every set 𝐋 of ⌊P/2⌋ pool bits, all but at most εn/2 A-positions can be matched into 𝐋 along Γ, and all but at most εn/2 B-positions into 𝐑 = [P] ∖ 𝐋.
- C is **(ε, δ)-robust** over F if every J with |J| ≤ εn has some ρ_J with NS_F(C|ρ_J) ≥ δn.

**Theorem L3 (repaired).** proved. Let Γ be ε-cut-matchable, C be (ε, δ)-robust over F, and g be 1-free of rank r over F. Take an roABP-IPS_LIN refutation (g_c) of F = Spread(C, g, Γ) over F in which the pool variables are read in one common order. The other variables may sit anywhere. Then

  Σ_{c live} rank G_c ≥ B(n′, ⌈δn⌉, r),  where n′ = n − ⌊εn⌋,

and the maximum width W of the g_c satisfies W ≥ B(n′, ⌈δn⌉, r)/(m·4^{tk}).

*Proof.*

- **The cut.** Let 𝐋 be the first ⌊P/2⌋ pool bits in the common order and 𝐑 the rest. Take the two matchings. Let J₀ be the set of gadgets with an unmatched position, so |J₀| ≤ εn.
- **Enlarge J.** Choose J ⊇ J₀ with |J| = ⌊εn⌋ exactly, discarding the matches of J ∖ J₀. Injectivity and the side condition persist on I = [n] ∖ J, and |I| = n′.
- **Restrict.** Robustness gives ρ_J with NS(C|ρ_J) ≥ δn. Pin a pair for each j ∈ J; for h_r use (0^t, 0^t) for 1 and (1^t, 1^t) for 0. By L2, F|ρ = (C|ρ_J)⋄g on n′ gadgets, aligned across (𝐋, 𝐑). Every one of the n′ base variables counts, including any that lost all its occurrences: the dual witness of L1 lives on the full cube of the n′ variables.
- **The refutation under ρ.** Each a_c becomes 0, or the indicator of its live lifted clause, and the identity holds on the remaining cube. A read-once oblivious program with constants substituted is a product of matrices in the induced order, with constant matrices absorbed. So rank_{𝐋,𝐑} G_c|ρ ≤ width(g_c). No multilinearisation of edge labels is needed, because only evaluation matrices are used.
- **Count.** L1 gives Σ_{live} rank ≥ B(n′, ⌈δn⌉, r). One raw tuple survives per base clause, with at most 4^{tk} words, so there are at most m·4^{tk} live indices. ∎

**Entropy estimate.** proved.

- Let 1/(r+1) ≤ α ≤ 1 with α n′ ≤ D. Then ln S(n′, D, r) ≤ n′[H(α) + (1−α) ln r], so ln B ≥ n′[α ln r − H(α)]. Here H is the natural-log entropy, S(n′, D, r) = Σ_{s ≤ n′−D} C(n′, s) r^s, and the sum bound is the usual weighted Chernoff estimate with u = (1−α)/(αr) ≤ 1.
- The function α ↦ α ln r − H(α) increases for α ≥ 1/(r+1).
- With D = ⌈δn⌉ and α = ⌈δn⌉/n′ → a = δ/(1−ε), this gives

  ln B ≥ ⌈δn⌉ ln r − n′ H(⌈δn⌉/n′) = n[δ ln r − (1−ε)H(a)] − O(ln n).

- The coefficient is positive exactly when ln r > H(a)/a. This hypothesis also gives a > 1/r > 1/(r+1), since H(a) ≥ −a ln a.
- **The other way.** If one keeps J₀ and does not enlarge it, the safe hypothesis is the stronger ln r > H(δ)/δ. The reason is that x ↦ δn ln r − x H(δn/x) is decreasing for x > δn, so the worst case is x = n.

The old proof's step "δn ≥ (δ/(1−ε)) n′" holds only when n′ ≤ (1−ε)n, the opposite of what matching gives. That is the fixed line.

## 4. Tseitin bases, sharpened (L5)

**Lemma L5 (sharpened).** proved, given the degree lemma quoted in the proof, which is not proved in this paper. Let H be d-regular on V with |δ_H(W)| ≥ h·min(|W|, |V ∖ W|) for every W. Let C = Tseitin(H) as a CNF on n = d|V|/2 edge variables, with odd total charge, over a field of characteristic ≠ 2. If ε < h/(2d), then C is (ε, δ)-robust with δ = h/(2d) − ε − h/(2n).

*Proof.*

- **Giant.** Fix |J| ≤ εn. Suppose every component of H − J had fewer than |V|/2 vertices. Then some union W of components has |V|/3 ≤ |W| ≤ 2|V|/3: take one component of size ≥ |V|/3 if there is one, and otherwise add components greedily. Then δ_H(W) ⊆ J, so h|V|/3 ≤ εd|V|/2, contradicting ε < 2h/(3d). So H − J has a component U with |U| ≥ |V|/2.
- **Charges.** Choose the values of J along a spanning tree of the contracted graph so that every component other than U has even charge, and satisfy those components. This further restriction only lowers NS degree. What remains is Tseitin(H[U] − J) as a CNF, with odd charge.
- **Degree.** This step uses a degree lemma that is not proved in this paper. For a connected graph G with odd total charge, over a field of characteristic ≠ 2, the NS degree of Tseitin(G) as a CNF is at least the toggle cutwidth tcw(G). Here tcw(G) is the least D for which some sequence of vertex sets leads from ∅ to the whole vertex set, each set obtained from the one before by adding or removing one vertex, with at most D edges leaving every set. Such a sequence passes a set of size ⌊|U|/2⌋ when G = H[U] − J, so tcw is at least the minimum cut at that size. The lemma is result R6 of the companion note of row P4 of the second note; that note is not published, and X29 recalls the statement. The independent review proves the same bound by a direct degree argument (its degree lemma with p = 2). Either gives NS ≥ min over W ⊆ U with |W| = ⌊|U|/2⌋ of |δ_{H[U]−J}(W)|.
- **The cut.** Such a W has |W| ≤ |V|/2, so |δ_H(W)| ≥ h|W| ≥ h(|V|/4 − 1/2). Every edge of δ_H(W) outside H[U] − J lies in J. Hence |δ_{H[U]−J}(W)| ≥ h|V|/4 − h/2 − εn = (h/(2d) − ε)n − h/2. ∎

The old δ was (h/6 − εd/2)/d = h/(6d) − ε/2, through the carving bound of Theorem P*, with an unspecified additive O(d) loss for the encoding. The new δ needs no carving step and carries no encoding loss.

## 5. The main theorem in characteristic ≠ 2 (L6, repaired)

**Lemma L4** (unchanged; the independent review re-checks it). Let the pool be P = 8nt and let every position choose Δ_Γ ≥ 40t/ε pool bits independently and uniformly. Then Γ is ε-cut-matchable with probability 1 − 2^{−Ω(n)}, simultaneously for every half-pool, hence for every order.

**Theorem L6 (repaired).** proved, given the degree lemma used in L5 (§4). Fix a field of characteristic ≠ 2, d ≥ 3, and d-regular graphs H with edge expansion h. Take ε < h/(2d), δ = h/(2d) − ε − o(1), and a = δ/(1−ε). Take t with r = 2^t − 1 > e^{H(a)/a}, g = h_r, Δ_Γ = ⌈40t/ε⌉, b = ⌈log₂(Δ_Γ + 2)⌉, and Γ from L4. Then F_n = Spread(Tseitin(H), h_r, Γ) has:

- N = 8nt + 2ntb = O(n) variables;
- at most |V|·2^{d−1}·2^{2tdb}·4^{td} = O(n) clauses, of width at most 2td(b+1);
- maximum width, for every roABP-IPS_LIN refutation over the field with a common pool order, at least

  W ≥ exp(n[δ ln r − (1−ε)H(a)] − O(ln n)) / (|V| 2^{d−1} 4^{td}) = 2^{Ω(N)}.

*Proof.* L3 + L4 + L5 + the entropy estimate of §3. ∎

**Full selectors.** Here Δ_Γ = P and b = ⌈log₂(P + 2)⌉. Γ is 0-cut-matchable once P ≥ 2nt, so J = ∅ and no robustness is used. The family has N = Θ(n log n) variables and poly(n) clauses of width O(log n). The bound is exp(n[δ ln r − H(δ)])/(m4^{td}): the exponent is linear in the base length n, and 2^{Ω(N/log N)} in N.

## 6. Robustness of random 3-CNF over every field (P3, repaired)

**Setting.** C has m = ⌈Δ_B n⌉ independently sampled clauses, each on three distinct variables with independent signs. Δ_B > ln 2/ln(8/7) ≈ 5.19 is constant. For a set S of clauses, ∂S is the set of variables lying in exactly one clause of S. C is an (s, β)-**boundary expander** if |∂S| ≥ β|S| whenever |S| ≤ s.

**Lemma P3 (repaired).** proved. Fix 0 < η < β < 1 and put a₀ = (3 + β)/2 < 2. Choose γ > 0 with a₀γ < 1 and Cγ^{2−a₀} < 1, where C = C(Δ_B, β) is the constant below. Put s = ⌊γn⌋, ε = ηγ/8 and δ = (β − η)γ/8. Then with probability 1 − o(1):

1. C is unsatisfiable;
2. for every J with |J| ≤ εn there is ρ_J ∈ {0,1}^J, chosen without reference to any field, with NS_F(C|ρ_J) ≥ δn for **every** field F.

*Proof.*

- **Unsatisfiable.** The expected number of satisfying assignments is 2^n(7/8)^m = o(1).
- **Expansion.** Suppose j clauses have fewer than βj boundary variables. Count incidences: boundary variables are hit once and the others at least twice, so the clauses use at most ⌊a₀j⌋ variables. For each j the expected number of such sets is at most C(m, j)·C(n, k_j)·(k_j/n)^{3j} ≤ [C(j/n)^{2−a₀}]^j, with k_j = ⌊a₀j⌋. Sampling distinct variables only lowers the containment probability. Sum with a vanishing ratio up to √n and with a fixed ratio below 1 from √n to s. So C is an (s, β)-boundary expander w.h.p.
- **Closure.** Fix |J| ≤ εn ≤ ηs/4 (large n). Start from S = ∅ and U = J. While some nonempty set T of at most ⌊s/2⌋ clauses outside S has |∂T ∖ U| < (β − η)|T|, put S := S ∪ T and U := J ∪ N(S).
  - **Invariant.** A boundary variable of S ∪ T outside J lies either in ∂S ∖ J or in ∂T ∖ U, the latter for the old U. So |∂S ∖ J| < (β − η)|S| for every nonempty accumulated S.
  - **Size.** If |S| ≤ s/4, the new set has size ≤ 3s/4 ≤ s. Expansion then gives β|S| ≤ |∂S| < (β − η)|S| + |J|, so η|S| < |J| ≤ ηs/4, and |S| < s/4 again.
  - S strictly grows, so the process stops.
  - At the stop, every nonempty set T of at most ⌊s/2⌋ remaining clauses has |∂T ∖ U| ≥ (β − η)|T|. That is, the CNF on the remaining clauses and the variables outside U is an (⌊s/2⌋, β − η)-boundary expander. In particular no remaining clause lies inside U.
- **Peel.** Every nonempty S′ ⊆ S has a boundary variable, since |S′| ≤ s. Repeatedly pick a clause of the current set with a variable unique in that set, set the variable to satisfy the clause, and delete the clause. A chosen variable occurs in no later clause, so the choices are consistent. Extend arbitrarily on the rest of U. This ρ′ satisfies every clause of S.
- **Residue.** C|ρ′ is unsatisfiable, since C is. Its clause–variable graph is the graph at the stop with the satisfied clauses deleted, and boundary expansion passes to subsets. Shortened clauses are allowed.
- **Degree.** By Mikša–Nordström, Theorem 4.2, an (s′, β′)-boundary expander has PC degree > β′s′/2 over every field, for any β′ > 0. So PC_F(C|ρ′) > (β − η)⌊s/2⌋/2 ≥ δn for large n. NS ≥ PC: derive the monomial multiples of the axioms, then sum.
- **Back to J.** ρ′ extends ρ_J := ρ′|_J, and NS degree does not increase under further restriction. So NS_F(C|ρ_J) ≥ δn. ∎

**Illustration.** computed (arithmetic only). Take Δ_B = 5.2, β = 0.1, η = 0.05. Then C(Δ_B, β) = eΔ_B·e^{a₀}a₀^{3−a₀} ≈ 125.6, so γ ≈ 1.9·10⁻⁵ (taken 10% below the threshold), δ = ε ≈ 1.2·10⁻⁷ and t = 25. The constants are existence constants only.

## 7. Rung 3 over every field (L6′, repaired)

**Theorem L6′ (repaired).** proved. Let C be the random 3-CNF of P3 with its constants ε, δ, and let a = δ/(1−ε). Take t with r = 2^t − 1 > e^{H(a)/a}, Δ_Γ = ⌈40t/ε⌉, b = ⌈log₂(Δ_Γ + 2)⌉, and Γ from L4. With high probability, F_n = Spread(C, h_r, Γ) has:

- N = 8nt + 2ntb variables;
- at most ⌈Δ_B n⌉·2^{6tb}·4^{3t} clauses, of width at most 6t(b+1);
- for **every** field F and every roABP-IPS_LIN refutation over F with a common pool order, maximum width

  W ≥ exp(n[δ ln r − (1−ε)H(a)] − O(ln n)) / (⌈Δ_B n⌉·4^{3t}).

The same formula serves all fields, because P3's ρ_J does not depend on the field.

*Proof.* As for L6, with P3 in place of L5. L1 holds over every field for h_r (second note, §4; the independent review gives a division-free witness, valid when −1 = 1). L2, L3 and L4 are combinatorial. ∎

**An explicit alternative over every field.** This construction is from the independent review, not from the present text, and it is not proved in this paper. It uses a guarded binary/ternary graph base on the degree-8 Margulis–Gabber–Galil-type graph, with ε = δ = 1/1024, t = 12 and r = 4095, and explicit lazy-walk selectors. It gives a deterministic linear-size, width-O(1) family with 2^{Ω(N)} over every field, for any fixed number of pool orders. It is cited here only for its constants.

## 8. The remark on characteristic 2, corrected

Old text: "Over F₂ the inner-product gadget is not 1-free (its matrix (J − H)/2 is not defined), but h_r is." Wrong.

**Correct statement.** proved.

- Over a field of characteristic 2, IP_m(x, y) = ⟨x, y⟩ mod 2 is the matrix A Aᵀ, where A is the 2^m × m matrix of all m-bit strings.
- Its column space is the space of linear functions x ↦ ⟨x, v⟩. These vanish at x = 0, while the all-ones vector does not. So IP_m is **1-free** in characteristic 2, and the same holds for rows.
- Its rank is **m**, since A has rank m and the m unit vectors give an identity submatrix. It is not 2^m − 1.
- As a gadget on t = m bits it has r = t. The diagonal gadget h_r has r = 2^t − 1.

The conclusion of that remark is unaffected: over F₂ one uses h_r. Over characteristic ≠ 2, IP_m has rank 2^m − 1 and is 1-free, as the first note says.

## 9. Status

- proved: L2 with raw codes and exact pinned bits; L3 with J enlarged; the entropy estimate; L5 with δ = h/(2d) − ε; L6; P3 through Mikša–Nordström 4.2; L6′. L5 and L6 use the degree lemma of §4, which is not proved in this paper.
- fixed: the inequality direction in L6/L6′, the clause count in L2, the guard and survival in L2, the P3 constants, and the remark on characteristic 2.
- The model is one common pool order (or one program linear in the placeholders). The independent review extends this to any fixed number of orders; that extension is not proved in this paper. Unboundedly many unrelated orders are not covered.
