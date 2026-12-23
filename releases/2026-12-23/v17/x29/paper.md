> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x29).

# Depth-three bounds and dense lifts

Depth, algebraic representation and the variables allowed to interact determine the reach of these rank arguments. We compare the depth-three calculation with the dense lifting construction. At each passage one must show that the restricted polynomial is still in the class for which the rank upper bound was proved. No unrestricted complexity separation follows here.

The paper has three parts, and each part numbers its own sections. The overview says where the lower bounds for restricted proof systems stand, and lists the results and the corrections. Part I proves the depth-three bounds (T1, T2, D3, D3a, D3b, D4). Part II bounds the Nullstellensatz degree of Tseitin formulas on graphs of degree four and five, reports a computation on a conjecture about their polynomial calculus degree, and shows that one proposed base for dense lifts fails. Two groups of results in the overview are proved in other papers: the repaired every-order bound in the last part of X27, and Theorems K and KU in the fourth part of X28.

**Names from other papers and notes.** NS_F(C) is the Nullstellensatz degree of a CNF C over the field F, and PC is polynomial calculus. The spread lift with its pool, selectors and gadget positions, the gadget h_r, robust CNFs, the rank measure M1 and the results L1 to L6′ and P3 are those of X27; they are cited in their repaired form, by the sections of the last part of X27. Q1 to Q7 and K1 to K5 are results of the fourth part of X28, cited by its sections. The ladder is the sequence of proof systems of X27: rung three is roABP-IPS_LIN in every common order of the pool (L6′), and rung four is IPS with multilinear formulas. Three sources are not published. What is taken from them is quoted without proof.

- **The independent review of X27**, a review of the every-order bound by a separate AI reader; X28 calls it the restriction review. Used here: its degree lemma for Tseitin formulas, its guarded graph base and its mod-3 graph system (all in §7 there).
- **A note on multilinear formulas**, the source of R1 to R9 and of Conjecture T.
  - R1: selector bits can be treated as field constants, so only pool bits count in a rank argument.
  - R2: when the selectors can realise every injective routing of the gadget positions into the pool, the partition of the pool does not matter, only the sizes of its two sides.
  - R3, the density barrier: an unsatisfiable CNF on L ⊔ R with m′ clauses of width ≤ w and |L| = a ≤ |R| has rank measure at most 32am′·2^{a − min(a/2, a²/(4m′w²))}. So near-full rank needs almost quadratically many clauses.
  - R4′: for the aligned lift C⋄h_r of a CNF C on n variables, the binary logarithm of the rank measure is t·NS(C) up to an additive error of n·H₂(ν) + n·2^{1−t} + tk + log₂ m, where ν = NS(C)/n, m is the number of clauses and k their width. Per pool bit this is ν/2 + O(1/t).
  - R5: if CNFs C_n of bounded width with poly(n) clauses have NS degree at least (1/2 + γ)n over a field, then the full-selector spread lift of C_n by h_r, where r = 2^t − 1 and t is large enough in terms of γ, needs top fan-in 2^{Ω(n)} in multilinear-ΣΠΣ-IPS_LIN over that field. The proof uses a uniformly random partition of the whole pool, and the note says that the threshold 1/2 is exactly where the method stops.
  - Conjecture T: such a family C_n exists, for some fixed width and some field.
  - R6: the Nullstellensatz degree of a Tseitin formula in the ±1 encoding is the toggle cutwidth of its graph. It is stated in Part II §1.
  - R9: the matrix lift. The base is a CNF on the entries of an a × a matrix Z. Alice holds blocks x_1, …, x_a of t bits, Bob holds y_1, …, y_a, and z_uv = [x_u = y_v ∈ [r]].
- **Notes on the polynomial calculus degree of Tseitin formulas**, the source of the statements G1 and G1-core. Part II §2 recalls what is used.

## Overview


Every statement below is a lower bound for a restricted proof system on explicit or random CNFs. Nothing here is a claim about P versus NP, and nothing is a claim of priority. The repeated-reads argument is that of the first three parts of X28 and of the independent review of X27, on which they rest. What the fourth part of X28 adds to it is labelled there.

## The ladder now

The ladder is no longer a single line. Above rung three it has two branches: more reads in one order, and more depth without an order. Both sit below rung four (multilinear formulas, or general oblivious programs), which is still blocked.

1. **Rung three (repaired).** roABP-IPS_LIN, in every common pool order, over every field. Spread lifts of random 3-CNF by h_r give linear-size, constant-width CNFs whose refutations need width exp(n[δ ln r − (1−ε)H(a)] − O(ln n)) = 2^{Ω(N)} (L6′). The proof now goes through:
   - J enlarged to ⌊εn⌋ before ρ_J is chosen;
   - L2 with raw b-bit guards, m·2^{2tkb}·4^{tk} clauses, and the exact pinned input bits;
   - P3 through Mikša–Nordström Theorem 4.2, with ε = ηγ/8 and δ = (β−η)γ/8.

   proved. X27, last part.
2. **Branch A: k reads in one word.** IPS_LIN certificates whose coefficient programs are oblivious and read the pool inside one common word of length ≤ kP. This is the repeated-reads argument of the first three parts of X28. The fourth part of X28 goes through it step by step, finds no broken step and sharpens its constants (switches 2k² − 1; determinant log₂w ≥ (P−1)/(8S_k) − 1/16). Built on it:
   - **Theorem K** (coefficient programs that read the pool inside one shared word of length ≤ kP; every field). For each fixed k: linear-size, constant-width CNFs, with one family serving all fields, and log₂w ≥ θ_k·c₀N/(t2\^k k²)·(1 − o(1)) as n → ∞. Here θ_k = [8·2\^k/(8·2\^k + b)]·[2k²/(2k² − 1)], and b is the number of bits of a selector code. θ_k tends to 1 only as k grows; at the illustrative constants (t = 25) it is about 0.60, 0.52, 0.65, 0.88 for k = 1, 2, 3, 5.
   - **Theorem KU** (coefficient programs that share one word reading each variable at most k times; every field). One linear-size family for every k ≤ log₂N/(6t+2) − O(1), with log₂w ≥ cN/(2^{(6t+2)k}k²). The lowest level of the family must have at least n₀ base variables, for a sufficiently large constant n₀. The family then exists; a random choice is shown to succeed w.h.p. only when n₀ grows with N. The third part of X28, called Uniform there, had an exponent B > 26113 in place of 6t + 2.

   Polynomial size reaches k ≤ log₂N − C₀. No two-set method passes k ≈ log₂N. proved. X28, fourth part.
3. **Branch B: depth three without an order.** Multilinear-ΣΠΣ-IPS_LIN, the first fragment of rung four.
   - **Characteristic ≠ 2, no Conjecture T needed.** Restricting the pool to two small random sets lowers the threshold from 1/2 to g* = max_u (1 − e^{−u})²/u ≈ 0.40726. Tseitin on random Δ-regular graphs with Δ ≥ 81, or Ramanujan graphs with Δ ≥ 116, crosses it. Top fan-in is 2^{Ω(n)} (D3), and 2^{Ω(N)} for linear-size, constant-width CNFs (D3b).
   - **Every field, for sums of products of β-juntas.** Any robust base works, including random 3-CNF (D4).

   proved. Part I.
4. **Rung four: multilinear formulas.** Still blocked. R3 (density barrier) rules out near-full rank for every injective lift. Restricting to small sets does not help, because Raz needs near-full rank on L ∪ R. The only shape R3 allows is the matrix lift of R9. Part II §3 characterises its image matrices (proved). It also examines a pigeonhole base seen through the lift, which had been proposed for it. That base is ruled out: it has an explicit certificate of total rank O(a³r), where a witness of rank ≈ r^a was needed (proved). No base for the matrix lift is known. Part II §3.
5. **Side line: the exact Tseitin PC-degree formula.** On the carving side, completeness reduces to G1 and a companion statement G2, and G1 is equivalent to G1-core, by unpublished notes that Part II §2 recalls. Not proved. It held on all five md20 tops, with 0 failures in 781 806 instances, so it now holds on 12 tops in all. A proof must open the derivation at the step where h ∈ x ∩ δW entered the core. conjecture; computed. Part II §2.

**What the next step needs.** For branch B in characteristic 2: a CNF family of constant width with NS_{F₂} ≥ (g* + γ)n (Conjecture T₂, which an outside theorem gives for growing width; Part I §7). The mod-3 graph system with the pattern 11 forbidden cannot be that family. For branch A beyond log₂N/(6t+2) at linear size: a routing other than independent lists (K5). For rung four: a base for the matrix lift with witness rank ≈ r^a; the pigeonhole base is ruled out (Part II §3).

## Finds

| # | Find | Tag | Where |
|---|---|---|---|
| L2–L6′ | **Repairs.** L2 now has raw codes, m·2^{2tkb}·4^{tk} clauses, and exact pinned bits. In L3, J is enlarged to ⌊εn⌋. The L6 exponent is n[δ ln r − (1−ε)H(a)]. P3 goes through Mikša–Nordström 4.2, with Δ_B > 5.19. L6′ is restated. The remark on characteristic 2 is corrected: IP_m is 1-free in characteristic 2, with rank m. The table of changes is in §0 there. | fixed | X27, last part |
| L5 | L5 sharpened: ε < h/(2d), δ = h/(2d) − ε − h/(2n). This is about 3 times the old δ, with no encoding loss. | proved | X27, last part, §4 |
| Q1–Q3 | Two-colour lemma with ≤ 2j² − 1 switches. Determinant log₂w ≥ (P−1)/(8S_k) − 1/16, with S_k = 2^{k+1}(k²−2k+3) − 6. Middle cut and AFSSV-type cuts for j ≤ 2. | proved | X28, fourth part, §1 |
| Q4 | Conjecture: every word of length kP has a split with sizes P/C^k and O(k) switches. | conjecture | X28, fourth part, §2 |
| Q5–Q7 | The rank step w^{#switches} is tight. The certificate pool can be 8tn2^k. Relations to R1, R2 and R3: R3 does not obstruct but caps log w ≤ (1−c′)tn/(2k²−1). Rung three is the case k = 1. | proved | X28, fourth part, §§3–6 |
| K1 | L4_k: random lists of size ≥ (4/(ρε))(2t ln(e/ρ) + 3t ln 2 + 1) match into every ρP-set. | proved | X28, fourth part, §7.1 |
| K2 | Theorem K: k-read L6′ for coefficient programs that read the pool inside one shared word of length ≤ kP, over every field; linear size, constant width. | proved | X28, fourth part, §7.2 |
| K3–K4 | Theorem KU with B = 6t + 2, for coefficient programs that share one word reading each variable at most k times, over every field, and the answer to "up to which k". | proved | X28, fourth part, §§7.3–7.4 |
| K5 | Design ceiling for linear size with independent lists. | idea | X28, fourth part, §7.4 |
| T1–T2 | Split lemma for two small random sets: φ(ρ) ≤ g*/(1−ρ), Chernoff tail, and g* is the limit of the method. | proved | Part I §2 |
| D3 | Depth-three multilinear ΣΠΣ IPS_LIN, characteristic ≠ 2, from Tseitin with ν > g* (plus slack): top fan-in 2^{Ω(n)}. | proved, given a degree lemma not proved in this paper; see Part I §3 | Part I §3 |
| D3a | Random Δ ≥ 81, Ramanujan Δ ≥ 116 and LPS examples. Exponents per edge: 0.61 at Δ = 300, 0.12 for LPS Δ = 198. | proved, given a degree lemma not proved in this paper; see Part I §3; computed | Part I §4; `d3_constants.py` |
| D3b | Linear-size, constant-width version: 2^{Ω(N)}. | proved, given a degree lemma not proved in this paper; see Part I §3 | Part I §5 |
| D4 | Products of β-juntas over every field, from any robust base. | proved | Part I §6 |
| T₂ | Conjecture T₂ for characteristic 2. The mod-3 graph system with the pattern 11 forbidden is ruled out as its base: NS_{F₂} ≤ N/4 + o(N). | conjecture; proved | Part I §7 |
| CW | Tseitin on 4-regular graphs has ν ≤ 0.161 + o(1), and on 5-regular graphs ν ≤ 0.1946 + o(1). Random-regular windows are [0.0837, 0.161] and [0.1277, 0.1946]. The crossing degree satisfies 6 ≤ Δ* ≤ 81. | proved | Part II §1 |
| md20 | G1 on the five md20 tops at d = 5: 0 failures. | computed | Part II §2 |
| IM | Image matrices of the R9 lift are block-diagonal all-ones with ≤ r blocks. The pigeonhole base through the lift is ruled out: it has a certificate of total rank O(a³r). | proved | Part II §3 |

## Corrections

- fixed. The first and the second note of X27 asserted the L6/L6′ exponent through δn ≥ (δ/(1−ε))n′. That inequality is backwards. Enlarging J to ⌊εn⌋ gives ln B ≥ n[δ ln r − (1−ε)H(a)] (X27, last part, §3).
- fixed. The L2 clause count (Δ+2)^{2tk} with one guard literal per position is wrong. The repaired count is 2^{2tkb}, with one guard per raw code (X27, last part, §2).
- fixed. The P3 constants of the second note of X27 (ε = ηγ/4, δ = cγ/2) are replaced by ε = ηγ/8 and δ = (β−η)γ/8 (X27, last part, §6).
- fixed. The remark of the second note of X27 that over F₂ the inner-product gadget IP is not 1-free is wrong. IP_m is 1-free with rank m there (X27, last part, §8).
- fixed. R5's "1/2 is exactly where the method stops" is true only for balanced partitions of the whole pool. With two small random sets, the method stops at g* (Part I §2).
- fixed. The summary of the note on multilinear formulas said that the one new idea the depth-three step needs is Conjecture T. That is superseded. Depth three needs only ν > g* in characteristic ≠ 2, and that is met. Conjecture T remains the threshold for Raz-type balanced partitions only.
- fixed. Two numbers in earlier drafts were wrong. The P3 illustration is t = 25, not 27. The draft table for Q2 has 8S_5 = 9168 and 8S_10 = 1 359 824, so S_5 = 1146 and S_10 = 169 978.
- fixed. The corollary in the first draft of the second part of X28, called Determinant there, had 2 log log and was wrong. The text printed in X28 has 3 log log, and the fourth part of X28 confirms it.

## Part I. The depth-three rung without Conjecture T: two small random sets


R5 reached multilinear depth-three IPS_LIN only from a base with NS degree above (1/2 + γ)n (Conjecture T), and the note that contains it recorded that Tseitin and XOR bases sit at 1/2. The repeated-reads argument of X28 restricts the pool to two small sets and fixes everything else. Doing that with **random** small sets lowers the threshold from 1/2 to

  g* = max_{u>0} (1 − e^{−u})²/u = 0.4072642…, attained at u* = 1.256431 (the root of 2u = e^u − 1).

Tseitin on high-degree expanders crosses g*. So the depth-three rung now stands without Conjecture T over every field of characteristic ≠ 2. A linear-size, constant-width version holds as well.

## 0. Summary

| # | Statement | Tag |
|---|---|---|
| T1 | **Split lemma, two small random sets.** Give every variable the role L (probability ρ), R (probability ρ) or fixed (1 − 2ρ), independently. A product of affine forms on disjoint supports then has cut rank ≤ 2^{split}, where split counts the forms meeting both L and R. E[split] ≤ φ(ρ)ρN, with φ(ρ) = sup_a f_ρ(a)/(aρ), f_ρ(a) = 1 − 2(1−ρ)^a + (1−2ρ)^a, and **φ(ρ) ≤ g*/(1 − ρ)**. split is a sum of independent indicators, so Chernoff applies. | proved |
| T2 | g* is the limit of φ(ρ) as ρ → 0, and the method cannot beat it. For fixed roles of densities (ρ, ρ), a random product of forms of size ⌈u*/ρ⌉ has expected split ≈ g*ρN. φ(1/2) = 1/2 recovers R5's threshold. | proved |
| D3 | **Depth three, char ≠ 2, no Conjecture T.** Let H be a multigraph with n edges and odd charge, whose cut at every vertex set of size ⌊\|V\|/2⌋ is ≥ νn. Suppose ν > (1+η)(g*/(1−ρ) + ε) + (H₂(ν) + 3·2^{−t})/t. Then the full-selector spread lift of Tseitin(H) by h_r, on a decoy-padded pool of (1+η)tn/ρ bits, needs top fan-in 2^{Ω(n)} in multilinear-ΣΠΣ-IPS_LIN over every field of characteristic ≠ 2. | proved, given a degree lemma not proved in this paper; see Part I §3 |
| D3a | **Random Δ-regular H, Δ ≥ 81**, has w.h.p. ν ≥ 1/2 − √(ln 2/Δ) > g* (first-moment count, Lemma FM). Explicit non-bipartite Ramanujan H, Δ ≥ 116, has ν ≥ 1/2 − √(Δ−1)/Δ > g*. Examples: Δ = 300 random, t = 256, gives s ≥ 2^{0.61n}/poly(n); LPS with Δ = 198 gives 2^{0.12n}/poly(n). | proved, given a degree lemma not proved in this paper; see Part I §3; computed (constants) |
| D3b | **Linear size, constant width.** The same holds with random constant-degree selector lists (positions miss a random small set only rarely) and ⌊ε′n⌋ inactive gadgets. That gives CNFs with O(N) clauses of width O(1) needing top fan-in 2^{Ω(N)}. | proved, given a degree lemma not proved in this paper; see Part I §3 |
| D4 | **Bounded-support factors, every field.** Take IPS_LIN coefficients that are sums of products of polynomials on disjoint supports of size ≤ β (any multilinear β-juntas). The weighted split is ≤ βρ·ρN. So **any** robust base with linear NS degree works, including random 3-CNF over every field: top fan-in 2^{Ω(N)}. | proved |
| T3 | **Conjecture T₂ (char 2).** Some CNF family with poly(n) clauses has NS_{F₂} ≥ (g* + γ)n. With such a family of constant clause width, D3 holds over every field (§7). Conjecture T itself (ν > 1/2) is no longer needed for depth three. | conjecture |
| fix | R5's sentence "the threshold 1/2 is exactly where the method stops" is true for uniformly random balanced partitions of the whole pool. Once the pool may be restricted to two small sets, the threshold is g*. | fixed |
| CW | Tseitin on 4-regular or 5-regular graphs has ν ≤ 0.161 + o(1) or 0.195 + o(1) (the cutwidth bounds of X30, with R6), far below g*. Degree ≥ 81 suffices (random), so the crossing degree lies between 6 and 81. Part II §1. | proved |

## 1. The model

**Multilinear-ΣΠΣ-IPS_LIN** (as in R5). An IPS_LIN refutation Σ_c a_c g_c + Σ_j h_j(x_j² − x_j) = 1 in which every g_c is a multilinear ΣΠΣ formula over all variables of the CNF (pool and selectors):

- g_c = Σ_{i=1}^{s} Π_j ℓ_{ij};
- each ℓ_{ij} is affine;
- for each i, the supports X_{ij} are pairwise disjoint.

The size is the largest top fan-in s. A single multilinear ΣΠΣ circuit linear in the placeholders is covered: setting y = e_c gives a multilinear ΣΠΣ of top fan-in ≤ s. Only the cube identity Σ_c a_c g_c = 1 is used.

## 2. The split lemma (T1, T2)

**Lemma T1.** proved. Fix ρ ∈ (0, 1/2). Every variable independently gets role L with probability ρ, role R with probability ρ, and is fixed otherwise. Let Π = Π_j ℓ_j be a product of affine forms on disjoint supports X_j, over any field. Set split = #{j : X_j ∩ L ≠ ∅ and X_j ∩ R ≠ ∅}.

1. For any constants on the fixed variables, and any further fixing of some L or R variables, rank_{L,R} Π ≤ 2^{split}.
2. E[split] = Σ_j f_ρ(|X_j|) ≤ φ(ρ)ρN, where N bounds Σ_j |X_j|.
3. **φ(ρ) ≤ g*/(1 − ρ)**, and φ(ρ) → g* as ρ → 0.
4. split is a sum of independent indicators. So for every ε > 0, P[split ≥ (φ(ρ) + ε)ρN] ≤ exp(−ε²ρN/(2φ(ρ) + ε)).

*Proof.*

1. An affine form has a coefficient matrix supported on its first row and first column, so its rank is ≤ 2, and ≤ 1 when its live variables are on one side. Coefficient matrices of polynomials on disjoint sets multiply as Kronecker products. Fixing variables only removes live variables, so a form counted as unsplit stays unsplit.
2. Inclusion–exclusion for one form, then linearity.
3. **Upper bound.**
   - Put x = (1−ρ)^a and y = (1−2ρ)^a. Since 1 − 2ρ ≤ (1 − ρ)², we have y ≤ x², so f_ρ(a) ≤ (1 − x)².
   - ln(1 − ρ) ≥ −ρ/(1−ρ) gives 1 − x ≤ 1 − e^{−v} with v = aρ/(1−ρ).
   - So f_ρ(a)/(aρ) ≤ (1 − e^{−v})²/(v(1 − ρ)) ≤ g*/(1 − ρ).
   - **Limit.** Take a = ⌈u*/ρ⌉. Then f_ρ(a)/(aρ) → (1 − e^{−u*})²/u* = g*.
4. The events [X_j split] depend on disjoint sets of independent roles. Use the Chernoff upper tail with the upper bound μ̄ = φρN on the mean and relative deviation θ = ε/φ: the exponent is θ²μ̄/(2 + θ) = ε²ρN/(2φ + ε). ∎

**T2 (the method stops at g\*).** proved. Fix any roles with |L| = |R| = ρN. Partition the N variables uniformly at random into forms of size a. The expected split is (N/a)·P[a random a-set meets L and R], which equals f_ρ(a)N/a up to 1 + O(a/N). At a = ⌈u\*/ρ⌉ this is g\*ρN(1 − O(ρ)). The partition is a uniformly random ordering of the variables cut into consecutive blocks, and exchanging two variables changes split by at most 2. By the bounded-differences inequality for random permutations (the Azuma–Hoeffding inequality for the martingale that reveals the ordering one position at a time; cited, standard), split is within O(√N) of its mean with probability at least 1/2. So one random partition has split ≥ (g\* − o(1))ρN with probability at least 1/2. Take K = e\^{δN} independent random products. A fixed role pattern is missed by all of them with probability at most 2\^{−K}, and there are at most 3\^N role patterns. Since 3\^N·2\^{−K} < 1 for large N, some choice of the products gives every pattern a product with split ≥ (g\* − o(1))ρN. So no choice of two sets of density ρ (random or not) gets below g\*·ρN against all multilinear ΣΠΣ formulas of exponential top fan-in. At ρ = 1/2, φ = 1/2 (forms of size 2 and 3), which is R5's threshold.

computed (program `split_threshold.py`, output `split_threshold.txt`; φ(ρ) is the largest value of f_ρ(a)/(aρ) over 1 ≤ a < 50/ρ + 10):

| ρ | 0.5 | 0.25 | 0.1 | 0.05 | 0.01 | 0.003 | 0.001 |
|---|---|---|---|---|---|---|---|
| φ(ρ) | 0.50000 | 0.44531 | 0.42046 | 0.41361 | 0.40850 | 0.40763 | 0.40739 |
| worst a | 2 | 5 | 13 | 25 | 126 | 419 | 1257 |

The same program runs a Monte Carlo over N = 200 000 variables (forms of one size, i.i.d. roles, three runs for each case). It matches f_ρ(a)/(aρ) in every case tried: ρ = 0.01 at a = 126, 20, 2; ρ = 0.25 at a = 5; ρ = 0.5 at a = 2. In the case ρ = 0.01, a = 2 only about 20 forms are split, and the three runs give 0.0085, 0.004 and 0.0085 against the predicted 0.0100.

The programs named in this paper and their saved outputs are in the folder `files`. Each takes no input and prints its saved output. `split_threshold.py` needs SciPy for one root; the others need only the Python standard library.

## 3. The theorem (D3)

**Construction.**

- H: a connected multigraph with n edges, maximum degree Δ, and odd total charge. C = Tseitin(H) as a CNF, with m ≤ |V|2^{Δ−1} clauses of width ≤ Δ.
- ν := min over W ⊆ V with |W| = ⌊|V|/2⌋ of |δ_H(W)|/n.
- Choose t ≥ 2, r = 2^t − 1, ρ ∈ (0, 1/2) and η, ε > 0.
- **Pool:** P = ⌈(1+η)tn/ρ⌉ bits. This is about 1/ρ times larger than needed; the extra bits are decoys.
- **Full raw selectors:** b = ⌈log₂(P + 2)⌉ bits per position, any pool bit or either constant.
- F = Spread(C, h_r, full), as in X27 (last part, §2). It has N = P + 2tnb = O(n log n) variables and m_F ≤ m·2^{2tΔb}·4^{tΔ} = poly(n) clauses of width ≤ 2tΔ(b+1) = O(log n).

**Theorem D3.** proved, given the degree lemma quoted in the proof, which is not proved in this paper. Let F be a field of characteristic ≠ 2, and write φ̄ = g*/(1 − ρ). Suppose

  ν > (1+η)(φ̄ + ε) + (H₂(ν) + 3·2^{−t})/t.

Then for n ≥ n₀(t, ρ, η, ε), every multilinear-ΣΠΣ-IPS_LIN refutation of F over F has top fan-in

  s ≥ min{ exp(ε²(1+η)tn/(2φ̄ + ε))/(4m_F),  2^{n[tν − H₂(ν) − 3·2^{−t} − (1+η)t(φ̄+ε)] − 1}/(m·4^{tΔ}) } = 2^{Ω(n)}.

*Proof.*

- **Roles.** Give the pool bits i.i.d. roles as in T1. With probability ≥ 1 − 2e^{−Ω(η²tn)}, both |L| ≥ tn and |R| ≥ tn, since E|L| = ρP ≥ (1+η)tn.
- **Splits.** There are at most s·m_F products, over all clause indices. By T1.4, with ρP ≥ (1+η)tn, some product has split ≥ (φ̄ + ε)ρP with probability ≤ s·m_F·exp(−ε²(1+η)tn/(2φ̄+ε)). If s is below the first term of the minimum, both good events hold for some roles. Fix them.
- **Selectors (R2).** Route the tn A-positions injectively into L and the B-positions into R; full selectors allow any routing. Set the selectors to these raw codes. Set every unused pool bit to 0: every fixed-role bit, and every L- or R-bit not used. By L2 (X27, last part, §2, with J = ∅), F|ρ = C⋄h_r, aligned across the used bits. At most m·4^{tΔ} clause indices are live.
- **Upper bound per coefficient (R1).** After substituting selectors and decoys, each g_c becomes a multilinear ΣΠΣ in the used bits with ≤ s products. Fixing variables does not raise split (T1.1). So rank_{L,R} g_c|ρ ≤ s·2^{(φ̄+ε)ρP}.
- **Lower bound.**
  - Over F with characteristic ≠ 2, NS_F(C) ≥ νn. Use the degree lemma of the independent review of X27 with p = 2, or R6: NS_CNF ≥ tcw ≥ the cut at the moment a toggle walk has ⌊|V|/2⌋ vertices. Neither source is published, so this step is quoted and not proved in this paper; R6 is stated in Part II §1.
  - L1 (X27, last part, §1) gives Σ_{live c} rank ≥ B(n, ⌈νn⌉, r).
  - Since ν ≥ 1/(r+1), the entropy estimate of X27 (last part, §3) gives log₂ B ≥ n[ν log₂ r − H₂(ν)] ≥ n[tν − H₂(ν) − 3·2^{−t}], using log₂(2^t − 1) ≥ t − 2^{1−t}/ln 2.
- **Compare.** m·4^{tΔ}·s·2^{(φ̄+ε)ρP} ≥ 2^{n[tν − H₂(ν) − 3·2^{−t}]}, and ρP ≤ (1+η)tn + 1. ∎

**Why this does not contradict R3.** The restricted CNF has m′ = O(n) live clauses and a = tn bits per side. R3 forbids near-full rank, which multilinear formulas via Raz would need. Here a constant fraction ν·a of the full rank is enough, because the products lose a constant fraction φ̄ too. D3 sits exactly in the room R3 leaves.

## 4. Bases that cross g* (D3a)

**Corollary D3a.** proved, given a degree lemma not proved in this paper; see Part I §3.

1. **Random Δ-regular H, Δ ≥ 81.** Write H_e(κ) = −κ ln κ − (1 − κ) ln(1 − κ) for the entropy in nats. For every fixed Δ ≥ 3 let κ_Δ ∈ (0, 1/2) be the solution of H_e(κ) = (1 − 2/Δ) ln 2. A random Δ-regular graph has w.h.p. ν ≥ κ_Δ − o(1), by a first-moment count in the pairing model (Lemma FM below). Moreover κ_Δ > 1/2 − √(ln 2/Δ), and κ_Δ increases with Δ. One has κ_80 = 0.407187 < g\* < κ_81 = 0.407759. So this bound gives ν > g\* w.h.p. when Δ ≥ 81, and not when Δ ≤ 80. The closed form 1/2 − √(ln 2/Δ) also exceeds g\* exactly when Δ ≥ 81.
2. **Explicit.** A non-bipartite Δ-regular graph with second eigenvalue λ has |δ(W)| ≥ (Δ − λ)|W||V ∖ W|/|V|, so ν ≥ (1 − λ/Δ)/2 − O(1/|V|). Ramanujan graphs (λ ≤ 2√(Δ−1)) give ν ≥ 1/2 − √(Δ−1)/Δ, which exceeds g* for Δ ≥ 116. For LPS graphs with Δ = p + 1: p = 197 gives ν ≥ 0.4291, and p = 1021 gives ν ≥ 0.4687.
3. In both cases D3 applies with ρ, η small, t large and ε balanced.

**Lemma FM (first-moment bisection bound).** proved. Fix Δ ≥ 3, and let G be a uniformly random simple Δ-regular graph on V vertices, V → ∞. With κ_Δ as in item 1, for every fixed κ < κ_Δ, w.h.p. every vertex set W with |W| = ⌊V/2⌋ has |δ_G(W)| ≥ κ·|E(G)|. Hence ν(G) ≥ κ_Δ − o(1) w.h.p. Moreover κ_Δ > 1/2 − √(ln 2/Δ).

*Proof.*

- **Model.** Take ΔV points, Δ in each of V cells, and a uniformly random perfect matching of the points. Contracting the cells gives a multigraph G′. It is simple with probability tending to e\^{−(Δ²−1)/4} > 0, and conditioned on that it is uniform (Bender–Canfield; Bollobás; cited, standard). So an event of probability o(1) for G′ has probability o(1) for G.
- **One set W.** Let V be even and M = ΔV/2 = |E|, so that each side of W holds M points. The number of matchings with exactly k pairs across is N_k = C(M, k)²·k!·((M − k − 1)!!)² when M − k is even, and 0 otherwise. The number of all matchings is (2M − 1)!!. With k = κM, Stirling's formula gives ln(N_k/(2M − 1)!!) = M[H_e(κ) − ln 2] + O(ln M), uniformly in k. For V odd, Δ is even and the two sides hold M − Δ/2 and M + Δ/2 points, which changes the estimate only within the O(ln M).
- **All sets W.** There are at most 2\^V sets W, and H_e increases on [0, 1/2]. So for κ ≤ 1/2 the expected number of sets W with |δ(W)| ≤ κM is at most exp(V[ln 2 − (Δ/2)(ln 2 − H_e(κ))] + O(ln V)). For κ < κ_Δ we have ln 2 − H_e(κ) > (2/Δ) ln 2, so the exponent is −Ω(V). Markov's inequality gives the first statement.
- **The closed form.** For 0 < x < 1/2, ln 2 − H_e(1/2 − x) = ½[(1 + 2x) ln(1 + 2x) + (1 − 2x) ln(1 − 2x)] = Σ_{m≥1} (2x)\^{2m}/(2m(2m − 1)) > 2x². At x = √(ln 2/Δ), which is below 1/2, this gives H_e(1/2 − x) < (1 − 2/Δ) ln 2 = H_e(κ_Δ). Hence 1/2 − x < κ_Δ. ∎

Lemma FM is not new. It is the first-moment method in the pairing model, which Bollobás used for the isoperimetric number of random regular graphs (B. Bollobás, The isoperimetric number of random regular graphs, European J. Combin. 9 (1988), 241–244). We have not read that paper at the source. Kolesnik and Wormald (Lower bounds for the isoperimetric numbers of random regular graphs, arXiv:1311.6555) report that it gives lower bounds for every d ≥ 3 by this method, and they quote from it the form d/2 − √(d log 2) as d → ∞. The proof is printed here because item 1 uses the bound at the finite degree 81, where the margin over g\* is small. The first moment does not show that Δ ≤ 80 fails: the true crossing degree may be lower.

computed (program `d3_constants.py`, output `d3_constants.txt`; ρ = η = 10⁻³; t is the best of 32, 48, 64, 96, 128, 192, 256; ε is chosen to balance the two terms of the minimum in D3; ν is taken from the closed forms of items 1 and 2; exponent in bits per edge):

| base | ν ≥ | t | ε | s ≥ 2^{(·)n}/poly |
|---|---|---|---|---|
| random, Δ = 100 | 0.4167 | 256 | 0.0048 | 0.0104 |
| random, Δ = 300 | 0.4519 | 256 | 0.0375 | 0.611 |
| random, Δ = 1000 | 0.4737 | 256 | 0.0564 | 1.348 |
| LPS, Δ = 198 | 0.4291 | 256 | 0.0167 | 0.124 |
| LPS, Δ = 1022 | 0.4687 | 256 | 0.0522 | 1.160 |

The constants are existence constants. The CNF has clauses of width 2tΔ(b + 1), about 10⁵·log n, and polynomially many clauses with a large fixed exponent.

## 5. Linear size and constant width (D3b)

**Corollary D3b.** proved, given a degree lemma not proved in this paper; see Part I §3. Keep H from D3a (char ≠ 2), and fix ρ, η, ε, t as there plus a small ε′ > 0. Let the pool be P = ⌈(1+η)tn/ρ⌉, and let each position choose Δ_Γ ≥ 24(1+η)t/(ρηε′) pool bits independently and uniformly, with raw codes of b = ⌈log₂(Δ_Γ + 2)⌉ bits. W.h.p. over Γ, F = Spread(Tseitin(H), h_r, Γ) has:

- N = P + 2tnb = O(n) variables and O(n) clauses of width 2tΔ(b+1) = O(1);
- top fan-in 2^{Ω(N)} for every multilinear-ΣΠΣ-IPS_LIN refutation over every field of characteristic ≠ 2.

*Proof.*

- **Matching into random sets.**
  - Condition on (1 + η/2)tn ≤ |L| ≤ 2ρP. If more than ε′n/2 A-positions fail to match into L, König–Ore gives S with |S| > ε′n/2 and T = N(S) ∩ L with |T| < |S| ≤ tn.
  - All choices of S then land in a set of size ≤ P − |L| + tn ≤ P(1 − ηρ/(3(1+η))).
  - Union over S (2^{tn}) and T (2^{2ρP}). For the stated Δ_Γ, E_Γ P_L[fail] ≤ e^{−n}. So some Γ fails on at most a quarter of role draws; a random Γ does so w.h.p. Same for B into R.
- **Robust base.**
  - Inactive gadgets J, enlarged to |J| = ⌊ε′n⌋, are pinned as in L2.
  - Let c > 0 be such that every vertex set C with |C| ≤ |V|/2 has |δ_H(C)| ≥ c|C|. A Δ-regular H with second eigenvalue λ has c = (Δ − λ)/2. A random Δ-regular H has such a constant w.h.p., for instance c = (Δ − 2√(Δ−1))/2 − o(1) by Friedman's theorem on the second eigenvalue (J. Friedman, A proof of Alon's second eigenvalue conjecture and related problems, Mem. Amer. Math. Soc. 195 (2008); cited, standard). Take ε′ < c/Δ.
  - H − J has a component U with |U| ≥ |V|/2. Otherwise the boundaries of the components would have at least c|V| edges in all. They lie in J, and each edge is counted at most twice, while 2|J| ≤ ε′Δ|V| < c|V|. Every other component C satisfies |δ_H(C)| ≥ c|C|, and those edges lie in J. So |V ∖ U| ≤ 2|J|/c.
  - Let W ⊆ U with |W| = ⌊|U|/2⌋. Add x = ⌊|V|/2⌋ − |W| ≤ |J|/c + 1/2 vertices to W, to get W′ with |W′| = ⌊|V|/2⌋. Then |δ_H(W′)| ≥ νn. Moving one vertex changes a cut by at most Δ, so |δ_H(W)| ≥ νn − Δx.
  - Every edge of δ_H(W) that is not an edge of H[U] − J lies in J. Hence |δ_{H[U]−J}(W)| ≥ νn − Δ(|J|/c + 1/2) − |J| ≥ (ν − ε′(1 + Δ/c))n − Δ/2. Here ν is the ν of D3, the minimum over exact bisections, so the bound of D3a.1 may be used for random H.
  - NS(C|ρ_J) ≥ (ν − O(ε′))n′ by the same degree lemma, after pushing the odd charge into U. The O(ε′) is ε′(1 + Δ/c) and depends only on Δ/c.
- **Rest.** The rest of D3's proof is unchanged. The number of live clauses is O(n). ∎

## 6. Bounded-support factors over every field (D4)

**Model.** IPS_LIN coefficients g_c = Σ_{i≤s} Π_j Q_{ij}, where for each i the Q_{ij} are multilinear polynomials on pairwise disjoint supports of size ≤ β. This is depth-four multilinear ΣΠ(ΣΠ) with bottom support ≤ β, that is, sums of products of β-juntas.

**Corollary D4.** proved. Let C be any (ε′, δ)-robust CNF over F with linear NS degree. Examples: random 3-CNF over every field (P3; X27, last part, §6), or the guarded graph base of the independent review of X27. Take ρ ≤ δ/(8β) and the full-selector spread lift, or the sparse one with random lists of size Δ_Γ ≥ 24(1+η)t/(ρηε′) as in D3b, with a decoy pool of (1+η)tn/ρ bits. Then every such refutation over F has s ≥ 2^{Ω(n)}.

*Proof.*

- A factor Q on X has rank_{L,R} ≤ 2^{min(|X∩L|, |X∩R|)}.
- With independent roles, E[min(|X∩L|, |X∩R|)] ≤ E[|X∩L|·1{X∩R ≠ ∅}] ≤ |X|ρ·(|X|−1)ρ ≤ βρ²|X|. Summed over the factors this is ≤ βρ·ρN.
- The per-factor terms are independent and bounded by β/2, so Hoeffding gives concentration.
- The lifted measure is ≈ 2^{tδn}. The split side is ≈ 2^{(βρ + ε)(1+η)tn} ≤ 2^{(δ/8 + ε)(1+η)tn}. Choose ε ≤ δ/8 and t ≥ 4H₂(δ)/δ. ∎

This covers every field, through random 3-CNF, for this depth-four class. Products of forms of unbounded support (depth three) are where g* enters, and where the base must have large ν.

## 7. Characteristic 2 and the status of Conjecture T (T3)

- In characteristic 2, Tseitin mod 2 has NS degree O(Δ), so D3 needs another base.
- The mod-3 graph system of the independent review of X27, with a 2-bit encoding, has raw NS degree ≥ the half-cut in edges. That is only ν_raw ≥ 1/4 relative to its N = 2|E| raw variables.
- **Proposition Mod3-Upper.** proved. Encode the edge values 0, 1, 2 by the bit pairs (u_e, v_e) = 00, 01, 10, and forbid the pattern 11 by a clause ¬u_e ∨ ¬v_e on every edge. For a connected graph H of maximum degree Δ, the mod-3 system then has NS_{F₂} ≤ tcw(H) + 2Δ ≤ N/4 + O(Δ√(|V| log |V|)). For bounded degree this is N/4 + o(N), below g\*N. So with this encoding ν_raw ≤ 1/4 + o(1), not 1/2, and the system cannot serve Conjecture T₂.
  - *Proof.* A refutation of a given degree is a solution of a linear system with coefficients in F₂, so NS_{F₂} = NS_{F₄}. Work over F₄ = F₂(ω). Put χ_e = 1 + ωu_e + ω²v_e and ψ_e = 1 + ω²u_e + ωv_e, both of degree 1. On 00, 01, 10 they take the values 1, ω, ω² and 1, ω², ω: the character of the edge value and its inverse. Both vanish at 11, and χ_e·ψ_e = 1 + u_e v_e, which is 1 modulo the clause forbidding 11.
  - For a vertex set W let M_W be the product over the edges e of δW of χ_e or ψ_e, according to the orientation of e. Its degree is |δW|. Write M_v when W is the single vertex v, and b_v for the charge of v. The polynomial M_v − ω\^{b_v} vanishes on every assignment that satisfies the clauses at v and at its edges. So it is a combination of those clauses of degree ≤ 2Δ.
  - Follow a toggle walk ∅ = W₀, …, W_T = V of width tcw(H). When a vertex v enters W, multiply its relation by M_W: the product M_W·M_v is the product M for the new set, times factors 1 + u_e v_e on the edges that cancel. When v leaves W, use the inverse characters at v in the same way. Each step has degree ≤ tcw(H) + 2Δ, and the steps telescope to 1 − ω\^s ≠ 0, where s is the sum of the charges. Last, tcw(H) ≤ cutwidth(H) ≤ |E|/2 + O(Δ√(|V| log |V|)), by a random order of the vertices. ∎
  - computed: C₄, C₆ and K₄ have NS_{F₂} = 5, 5, 8, against the bounds 6, 6, 10. When 11 is read as 0 instead of being forbidden, as in the independent review of X27, no upper bound of this kind is proved. On the 12 graphs with at most 8 edges that were computed exactly, the degree over F₂ is the same under both conventions. The program `mod3.py` (output `mod3.txt`) computes the degree by linear algebra over F₂ for nine of the twelve, with charge 1 at one vertex: the cycles C₄ to C₇, K₄ minus an edge, K₄, K_{2,3}, the doubled triangle and K_{3,3} minus an edge. For the other three, K₄ with one, two and three added edges, the values come from an earlier computation. That program is not published.
- **Conjecture T₂.** conjecture. Over F₂ (or any field of characteristic 2) some family of CNFs with poly(n) clauses has NS degree ≥ (g* + γ)n. The mod-3 graph system with the pattern 11 forbidden is not such a family, and the computations give no support for the other convention. Another base is needed.
- **Random k-CNFs.** cited. J. Conneryd, Random (log n)-CNF Formulas Are Hard for Depth-2 Frege with Modular Gates, arXiv:2610.40397 (October 2026), Theorem 1.1: for ω(1) ≤ k ≤ O(log n), a random k-CNF on n variables with n·2\^k clauses is w.h.p. unsatisfiable and needs polynomial calculus degree above n/2 − 4n/√k over every field. NS degree is at least polynomial calculus degree. So that theorem gives the statement of T₂ as written, with clauses of width growing with n. We read its statement, not its proof, and the preprint is not refereed. For D3 this is not yet enough: the lift of §3 has polynomially many clauses only when the base has constant width. A draft argument for constant k, built on Theorem 3.1 of the same preprint, has not been checked and is not used here. So D3 in characteristic 2 stays open in this paper.
- **Conjecture T** (ν > 1/2) is no longer needed for depth three in characteristic ≠ 2. It remains the threshold for balanced random partitions of the whole pool. Those are what Raz's method uses for multilinear formulas, and R3 blocks that route for injective lifts anyway.

## 8. Where it sits

- The fragment is multilinear depth-three IPS_LIN (sums of products of affine forms on disjoint supports) for CNFs. It is a special case of the first open problem in §1.3 of T. Hakoniemi, N. Limaye and I. Tzameret, Hard CNF Instances for Ideal Proof Systems, arXiv:2605.04544: constant-depth IPS with low individual degree, here degree 1 and depth 3, in the linear-in-placeholders version.
- The public constant-depth multilinear IPS lower bounds known to us are for knapsack-type algebraic instances, not CNFs: Govindasamy–Hakoniemi–Tzameret FOCS'22, and T. Elbaz, N. Govindasamy, J. Lu and I. Tzameret, Lower Bounds against the Ideal Proof System in Finite Fields, arXiv:2506.17210 (STOC 2026), over finite fields. The latter abstract states a transfer to CNFs only from non-multilinear constant-depth IPS lower bounds.
- A further paper to compare with is A. R. Behera, M. R. D. Hansen, N. Limaye and S. Srinivasan, Separation Results for Constant-Depth and Multilinear Ideal Proof Systems, arXiv:2601.06299 (January 2026). By its abstract it proves a depth hierarchy for constant-depth IPS and a separation for multilinear IPS_LIN, on algebraic instances, by the multiples method and the functional method. We have read this paper and arXiv:2506.17210 by their abstracts only, and have not compared D3 with them line by line.
- The method here is restriction plus the rank measure M1 of X27, not the functional method.
- D3 should be compared with those papers and with Forbes–Shpilka–Tzameret–Wigderson. No priority claim.

## Part II. Cutwidth and the toggle-cutwidth theorem; G1-core on the md20 tops; dense lifts


## 1. What the cutwidth bounds of X30 give for R6 (CW)

**Sources.** X30 gives cutwidth ≤ 0.321996332N + O(N/log²N) for maximum degree 4, and ≤ 0.486368013N + O(N/log²N) for maximum degree 5, with N vertices. The bisection bound for degree 4 is (38701/120000)N + O(N/log²N), from X24. These results are cited from those two papers and are not re-checked here.

**R6.** This is quoted from the unpublished note on multilinear formulas and is not proved here. Let H be connected with maximum degree Δ and odd total charge. The toggle cutwidth tcw(H) is the least D for which there is a sequence ∅ = W₀, W₁, …, W_T = V of vertex sets, each obtained from the one before by adding or removing one vertex, with |δW_i| ≤ D for all i. NS_± is the NS degree of Tseitin(H) in the ±1 encoding, with the multilinear degree convention, and NS_CNF is the NS degree of its 0/1 CNF encoding. bisection(H) is the least |δW| over the vertex sets W with |W| = ⌊|V|/2⌋. Over a field of characteristic ≠ 2:

- NS_±(Tseitin(H)) = tcw(H);
- bisection(H) ≤ tcw(H) ≤ cutwidth(H);
- tcw ≤ NS_CNF ≤ tcw + ⌊Δ/2⌋.

**Proposition CW.** proved, from R6 and the cutwidth bounds of X30. Let H be a loopless multigraph on N vertices with n edges, N large.

1. **Δ ≤ 4.** NS_±(Tseitin(H)) ≤ 0.322N and NS_CNF ≤ 0.322N + 2. For 4-regular H (n = 2N), ν := NS_CNF/n ≤ 0.161 + o(1).
2. **Δ ≤ 5.** NS_± ≤ 0.4864N and NS_CNF ≤ 0.4864N + 2. For 5-regular H (n = 5N/2), ν ≤ 0.1946 + o(1).
3. **Lower side (random regular).** bisection ≤ tcw ≤ NS_CNF, and Lemma FM (Part I §4), which holds for every fixed Δ ≥ 3, gives w.h.p. bisection ≥ (Δ/4 − √(Δ ln 2)/2)N. So:
   - random 4-regular: ν ∈ [0.0837, 0.161];
   - random 5-regular: ν ∈ [0.1277, 0.1946].
4. **Carving side.** A linear order gives a caterpillar carving, so carving width ≤ max(cutwidth, Δ). On degree-4 graphs every carving-side quantity of the notes recalled in §2 (the carving width cw, and the window ⌊cw/2⌋ + 1 of their Theorem P*) is therefore ≤ 0.322N + O(1).

**What this means on the ladder.**

- **Depth three (Part I).** The threshold is now g* ≈ 0.4073, and the old one was 1/2. Tseitin on 4-regular and 5-regular graphs is far below both: ν ≤ 0.195 + o(1). So D3 needs high degree. The crossing degree Δ* of random Δ-regular Tseitin lies in **6 ≤ Δ* ≤ 81**: the lower end from Proposition CW, the upper from Lemma FM (Part I §4).
  - idea: if tcw ≈ bisection asymptotically, the Dembo–Montanari–Sen formula bisection ≈ (Δ/4 − P*√Δ/2)N, with P* ≈ 0.7632, puts Δ* near (P*/(1/2 − g*))² ≈ 68.
- **Rung three (L6).** A 4-regular Tseitin base has δ ≤ ν ≤ 0.161 + o(1). The per-pool-bit rate of any aligned h_r-lift of it is ≤ ν/2 + O(1/t) ≤ 0.081 + O(1/t) (R4′). Bounded-degree Tseitin is a fine base for rung three, but a poor one for rate.
- **The gap tcw versus bisection.** The new bounds bracket tcw on degree 4 from above only through cutwidth. The bisection bound of X24 is an upper bound on the lower end of R6's window, not on tcw. Whether tcw(H) = bisection(H) + o(N) for random bounded-degree H is open (conjecture). The 12 small graphs computed in the note that contains R6 (the prism and one random graph have bisection < tcw) say nothing about asymptotics. The program for them is not published.

## 2. G1-core: the md20 tops (computed)

**What is recalled.** This section rests on unpublished notes of this project on the polynomial calculus degree of Tseitin formulas. Their definitions and results are quoted without proof, as far as the computation and the observation below need them.

- **Setting.** H is a connected graph with n vertices, m edges, maximum degree Δ and odd total charge. In this section n counts vertices. Tseitin(H) is taken in the ±1 encoding, with one variable y_e for each edge, over a field of characteristic ≠ 2. Write cw for the carving width of H and lo = max(Δ, ⌊cw/2⌋ + 1). The notes prove that the PC degree is lo or lo + 1 (their Theorem P\*) and propose an exact formula that says which. Completeness is the half of that formula which gives PC degree lo + 1. A top is a graph with PC degree lo + 1, and the carving side is the case lo > Δ.
- **The closure.** Fix d. A point is an edge set of size ≤ d. It is small if its size is ≤ d − 1 and big if its size is d. For a vertex set W put f(W) = |δW|. A relation (S, W) stands for y^S = σ_W y^{S Δ δW} with a sign σ_W. Its ends are the points S and S Δ δW, and it is interior if both ends are small. 𝓡_d is the least set of relations that contains the axioms (∅, {v}) for the vertices v of degree ≤ d, is closed under composition, which takes (x, W₁) and (x Δ δW₁, W₂) to (x, W₁ Δ W₂), and is closed under translation of interior relations, which takes (S, W) to (S Δ e, W) for an edge e. The closure refutes at degree d when (∅, V) ∈ 𝓡_d, which reads 1 = −1. A vertex set X carries an interior relation if some interior (S, X) lies in 𝓡_d, and X is full if every relation on X with both ends of size ≤ d lies in 𝓡_d.
- **G1.** conjecture. Let d > Δ. If (x, X) ∈ 𝓡_d with f(X) ≤ 2d − 3, |x| ≤ d − 1 and |x Δ δX| = d, then X carries an interior relation.
- **G1-core.** conjecture. Let (x, X_c) ∈ 𝓡_d be a core relation: f(X_c) = 2d − 2 and |x| = d − 2, or f(X_c) = 2d − 1 and |x| = d − 1, and the far end y = δX_c ∖ x is big. Let y′ be a big point reached from y by the translate, by an edge g ∈ y ∩ y′, of an interior relation (q, W) with q = y − g, and put p = q Δ δW = y′ − g. If f(X_c Δ W) ≤ 2d − 3, then X_c Δ W carries an interior relation.
- **What the notes prove.** They reduce completeness on the carving side to G1 and a companion statement G2, and they prove that G1 holds if and only if G1-core does (their result C5). Their Lemma C3 gives the conclusion of G1-core when X_c is replaced by a full set X₁ with a relation (x, X₁) from a small x to a big y. In the second case of its proof, |x| = d − 1 and g ∉ x, and the proof picks an edge h ∈ x ∩ y′.
- **The graphs.** The list md20 of the notes consists of graphs with 20 vertices and maximum degree 4. Its tops on the carving side with lo = 5 > Δ are the five graphs of the table below, numbered as in that list. Each has n = 20, m = 39 and Δ = 4. Earlier runs covered the 4-cube graph Q4 and six 4-regular tops with 16 and 18 vertices.

**The computation.** computed. A program builds 𝓡_d exactly, as a union-find structure on all points with labels in F₂^V, and tests every instance of G1. It was run at d = lo = 5 on the five md20 tops, and took about 20 s for each graph. In the table, points is the number of edge sets of size ≤ d, and cw and PC are the carving width and the PC degree found in the notes. The program is not published.

| graph | d | points | sets with f ≤ 2d−3 | G1 instances | failures |
|---|---|---|---|---|---|
| md20 #1 (cw 8, PC 6) | 5 | 667 928 | 178 | 93 966 | **0** |
| md20 #4 (cw 8, PC 6) | 5 | 667 928 | 170 | 90 048 | **0** |
| md20 #9 (cw 8, PC 6) | 5 | 667 928 | 244 | 208 752 | **0** |
| md20 #12 (cw 9, PC 6) | 5 | 667 928 | 240 | 198 624 | **0** |
| md20 #18 (cw 8, PC 6) | 5 | 667 928 | 236 | 190 416 | **0** |

None of the five is refuted at d = 5, which agrees with the PC degree 6 found in the notes. The other md20 tops have lo = 4 = Δ and are outside G1's regime (d > Δ). With the earlier runs on Q4 and on the six 4-regular tops, G1, and hence G1-core, now holds on 12 tops: 0 failures in about 1.11 million instances.

**G1-core: status.** conjecture, not proved here. One structural observation does hold. proved: in every G1-core instance, the witness h ∈ x ∩ y′ needed by the second case of Lemma C3 lies in p ∩ δW and outside y. So the composition that would prove G1-core must use an edge of δW that the core x already contains. A proof must open the derivation of (x, X_c) at the step where h entered the core. This sharpens the plan of the notes, an induction on how cores are born, to an induction on the step where h ∈ x ∩ δW was created. That step is not carried out here.

## 3. Dense lifts (R9)

- Rung four (multilinear formulas, via Raz) needs near-full rank on the restricted cut. R3 rules that out whenever the restricted formula has O(n) live clauses. That covers every injective lift, including all of D3's.
- Restricting to two small random sets (Part I) does not change this. Raz's bound for the restricted formula on L ∪ R is S·2^{|L∪R|/2 − |L∪R|^{δ}}, so the measure must still be within 2^{|L|^{δ}} of 2^{|L|}.
- The R9 matrix lift (each Alice block shared by about a gadgets) is still the only shape R3 allows.
- **Image matrices.** proved. The matrices z_uv = [x_u = y_v ∈ [r]] are exactly those that, after permuting rows and columns, are block-diagonal with at most r all-ones blocks, plus zero rows and zero columns. Two nonzero rows are equal or disjoint, and the same for columns.
- **A candidate base.** idea. "Z is a permutation matrix": each row has a 1 (width a), and no two 1s share a row or a column (width 2). On images a permutation matrix needs a blocks of size 1×1, so this base is unsatisfiable on images exactly when r < a. It is the pigeonhole principle with a pigeons (rows) and r holes (values), seen through the lift.
- **The candidate does not work.** proved. The route needs a witness of rank ≈ r\^a against clause-restriction ranks 2\^{o(a)}. For r < a there is instead an explicit certificate over every field. It uses only the row axioms and the axioms "no two 1s in a column". The coefficient of each axiom has rank ≤ r + 1, and the ranks sum to at most a(r + 1) + C(a, 2)·a·r = O(a³r).
  - Here r = 2\^t − 1. Write ⊥ for the one value of a block of t bits that is not in [r]. If some x_u = ⊥, take the first such u. Then row u of Z is zero for every y. This is one rectangle for each u.
  - Otherwise x ∈ [r]\^a. Since r < a, two blocks of x agree. Take the first such pair u₁ < u₂, and let α be their common value. If no y_v equals α, row u₁ of Z is zero. If some y_v equals α, take the first such v: then z_{u₁v} = z_{u₂v} = 1, two 1s in column v.
  - These rectangles partition all pairs (x, y), and on each of them the named axiom fails. Give each axiom the 0/1 indicator of its rectangles. The coefficients are supported where their axioms fail and sum to the all-ones matrix, so they form a certificate. A row axiom receives the rectangle of the first case and, for each α, one rectangle of the second (the union over u₂ of the x-sets, times the y with no entry α): rank ≤ 1 + r. A column axiom receives one rectangle for each α: rank ≤ r. ∎
  - If the row axiom of u is written as a CNF in (x_u, y), split each of its rectangles according to the first false clause. On such a rectangle x_u is fixed, to ⊥ or to α, so the choice depends on y only. Every clause still has rank ≤ r + 1.
  - computed, with x and y ranging over ([r] ∪ {⊥})\^a: at (a, r) = (3, 2) and (4, 3) the certificate has largest rank 3 and 4, and rank sums 25 ≤ 27 and 85 ≤ 88, over Q and modulo 2, 3 and 5. A separate program built the certificate on the whole grid and computed the rank of every coefficient matrix exactly. The program is not published.
- A base for the matrix lift is still missing. None is proved here.
