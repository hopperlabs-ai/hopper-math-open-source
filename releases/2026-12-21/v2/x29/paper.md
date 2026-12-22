> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-21.md#x29).

# Depth-three bounds and dense lifts

Depth, algebraic representation and the variables allowed to interact determine the reach of these rank arguments. We compare the depth-three calculation with the dense lifting construction. At each passage one must show that the restricted polynomial is still in the class for which the rank upper bound was proved. No unrestricted complexity separation follows here.

## Round six: the P versus NP bridge


Every statement below is a lower bound for a restricted proof system on explicit or random CNFs. Nothing here is a claim about P versus NP, and nothing is a claim of priority. The repeated-reads argument has joint attribution and belongs to the prior study and RestrictionReview; my part of it is labelled in `02`.

## The ladder now

The ladder is no longer a single line. Above rung three it has two branches: more reads in one order, and more depth without an order. Both sit below rung four (multilinear formulas, or general oblivious programs), which is still blocked.

1. **Rung three (repaired).** roABP-IPS_LIN, in every common pool order, over every field. Spread lifts of random 3-CNF by h_r give linear-size, constant-width CNFs whose refutations need width exp(n[δ ln r − (1−ε)H(a)] − O(ln n)) = 2^{Ω(N)} (L6′). The proof now goes through:
   - J enlarged to ⌊εn⌋ before ρ_J is chosen;
   - L2 with raw b-bit guards, m·2^{2tkb}·4^{tk} clauses, and the exact pinned input bits;
   - P3 through Mikša–Nordström Theorem 4.2, with ε = ηγ/8 and δ = (β−η)γ/8.

   proved. `01`.
2. **Branch A: k reads in one word.** IPS_LIN certificates whose coefficient programs are oblivious and read the pool inside one common word of length ≤ kP. This is the prior study's repeated-reads argument. I found no broken step and sharpened its constants (switches 2k² − 1; determinant log₂w ≥ (P−1)/(8S_k) − 1/16). Built on it:
   - **Theorem K.** For each fixed k: linear-size, constant-width CNFs, with one family serving all fields, and log₂w ≥ c₀N/(t2^k k²).
   - **Theorem KU.** One linear-size family for every k ≤ log₂N/(6t+2) − O(1), with log₂w ≥ cN/(2^{(6t+2)k}k²). `Uniform.md` had exponent B > 26113.

   Polynomial size reaches k ≤ log₂N − C₀. No two-set method passes k ≈ log₂N. proved. `02`.
3. **Branch B: depth three without an order.** Multilinear-ΣΠΣ-IPS_LIN, the first fragment of rung four.
   - **Characteristic ≠ 2, no Conjecture T needed.** Restricting the pool to two small random sets lowers the threshold from 1/2 to g* = max_u (1 − e^{−u})²/u ≈ 0.40726. Tseitin on random Δ-regular graphs with Δ ≥ 81, or Ramanujan graphs with Δ ≥ 116, crosses it. Top fan-in is 2^{Ω(n)} (D3), and 2^{Ω(N)} for linear-size, constant-width CNFs (D3b).
   - **Every field, for sums of products of β-juntas.** Any robust base works, including random 3-CNF (D4).

   proved. `03`.
4. **Rung four: multilinear formulas.** Still blocked. R3 (density barrier) rules out near-full rank for every injective lift. Restricting to small sets does not help, because Raz needs near-full rank on L ∪ R. The only shape R3 allows is the R9 matrix lift. This round characterises its image matrices (proved) and proposes a pigeonhole base seen through the lift (idea). Its witness rank is open. `04` §3.
5. **Side line: the exact Tseitin PC-degree formula.** Completeness reduces to G1-core (round five). Not proved. It held on all five md20 tops on Fleet, with 0 failures in 781 806 instances, so it now holds on 12 tops in all. A proof must open the derivation at the step where h ∈ x ∩ δW entered the core. conjecture; computed. `04` §2.

**What the next step needs.** For branch B in characteristic 2: a CNF family with NS_{F₂} ≥ (g* + γ)n (Conjecture T₂). For branch A beyond log₂N/(6t+2) at linear size: a routing other than independent lists (K5). For rung four: a base for the matrix lift with witness rank ≈ r^a.

## Finds

| # | Find | Tag | File |
|---|---|---|---|
| 01 | **Repairs.** L2 now has raw codes, m·2^{2tkb}·4^{tk} clauses, and exact pinned bits. In L3, J is enlarged to ⌊εn⌋. The L6 exponent is n[δ ln r − (1−ε)H(a)]. P3 goes through Mikša–Nordström 4.2, with Δ_B > 5.19. L6′ is restated. Line 88 is corrected: IP_m is 1-free in characteristic 2, with rank m. A constants table is in §0. | fixed | `01` |
| 01-L5 | L5 sharpened: ε < h/(2d), δ = h/(2d) − ε − h/(2n). This is about 3 times the old δ, with no encoding loss. | proved | `01` §4 |
| Q1–Q3 | Two-colour lemma with ≤ 2j² − 1 switches. Determinant log₂w ≥ (P−1)/(8S_k) − 1/16, with S_k = 2^{k+1}(k²−2k+3) − 6. Middle cut and AFSSV-type cuts for j ≤ 2. | proved | `02` §1 |
| Q4 | Conjecture: every word of length kP has a split with sizes P/C^k and O(k) switches. | conjecture | `02` §2 |
| Q5–Q7 | The rank step w^{#switches} is tight. The certificate pool can be 8tn2^k. Relations to R1, R2 and R3: R3 does not obstruct but caps log w ≤ (1−c′)tn/(2k²−1). Rung three is the case k = 1. | proved | `02` §§3–6 |
| K1 | L4_k: random lists of size ≥ (4/(ρε))(2t ln(e/ρ) + 3t ln 2 + 1) match into every ρP-set. | proved | `02` §7.1 |
| K2 | Theorem K: k-read L6′ over every field, linear size, constant width. | proved | `02` §7.2 |
| K3–K4 | Theorem KU with B = 6t + 2, and the answer to "up to which k". | proved | `02` §§7.3–7.4 |
| K5 | Design ceiling for linear size with independent lists. | idea | `02` §7.4 |
| T1–T2 | Split lemma for two small random sets: φ(ρ) ≤ g*/(1−ρ), Chernoff tail, and g* is the limit of the method. | proved | `03` §2 |
| D3 | Depth-three multilinear ΣΠΣ IPS_LIN, characteristic ≠ 2, from Tseitin with ν > g* (plus slack): top fan-in 2^{Ω(n)}. | proved | `03` §3 |
| D3a | Random Δ ≥ 81, Ramanujan Δ ≥ 116 and LPS examples. Exponents per edge: 0.61 at Δ = 300, 0.12 for LPS Δ = 198. | proved; computed | `03` §4, `compute/d3_constants.txt` |
| D3b | Linear-size, constant-width version: 2^{Ω(N)}. | proved | `03` §5 |
| D4 | Products of β-juntas over every field, from any robust base. | proved | `03` §6 |
| T₂ | Conjecture T₂ for characteristic 2. | conjecture | `03` §7 |
| CW | Tseitin with Δ ≤ 4 has ν ≤ 0.161, and with Δ ≤ 5 has ν ≤ 0.1946. Random-regular windows are [0.0837, 0.161] and [0.1277, 0.1946]. The crossing degree satisfies 6 ≤ Δ* ≤ 81. | proved | `04` §1 |
| md20 | G1 on the five md20 tops at d = 5: 0 failures. | computed | `04` §2, `compute/g1_md20_tops.log` |
| IM | Image matrices of the R9 lift are block-diagonal all-ones with ≤ r blocks. Pigeonhole base through the lift. | proved; idea | `04` §3 |

## Corrections

- fixed. Rounds four and five asserted the L6/L6′ exponent through δn ≥ (δ/(1−ε))n′. That inequality is backwards. Enlarging J to ⌊εn⌋ gives ln B ≥ n[δ ln r − (1−ε)H(a)] (`01` §3).
- fixed. The L2 clause count (Δ+2)^{2tk} with one guard literal per position is wrong. The repaired count is 2^{2tkb}, with one guard per raw code (`01` §2).
- fixed. Round five's P3 constants (ε = ηγ/4, δ = cγ/2) are replaced by ε = ηγ/8 and δ = (β−η)γ/8 (`01` §6).
- fixed. Round five's line 88 ("over F₂ IP is not 1-free") is wrong. IP_m is 1-free with rank m there (`01` §8).
- fixed. R5's "1/2 is exactly where the method stops" is true only for balanced partitions of the whole pool. With two small random sets, the method stops at g* (`03` §2).
- fixed. ROUND5's "the one new idea that step needs is Conjecture T" is superseded. Depth three needs only ν > g* in characteristic ≠ 2, and that is met. Conjecture T remains the threshold for Raz-type balanced partitions only.
- fixed. Two numbers I had written in this round's drafts were wrong. The P3 illustration is t = 25, not 27. The Q2 table has S_5 = 9168 and S_10 ≈ 1.36·10⁶.
- fixed. `Determinant.md` v1's corollary (2 log log) was wrong. The prior study's v2 already fixed it to 3 log log, and I agree.

## 03. The depth-three rung without Conjecture T: two small random sets


Round five's R5 (`F/round5/01` §4) reached multilinear depth-three IPS_LIN only from a base with NS degree above (1/2 + γ)n (Conjecture T), and recorded that Tseitin and XOR bases sit at 1/2. The repeated-reads argument (`02`) restricts the pool to two small sets and fixes everything else. Doing that with **random** small sets lowers the threshold from 1/2 to

  g* = max_{u>0} (1 − e^{−u})²/u = 0.4072642…, attained at u* = 1.256431 (the root of 2u = e^u − 1).

Tseitin on high-degree expanders crosses g*. So the depth-three rung now stands without Conjecture T over every field of characteristic ≠ 2. A linear-size, constant-width version holds as well.

## 0. Summary

| # | Statement | Tag |
|---|---|---|
| T1 | **Split lemma, two small random sets.** Give every variable the role L (probability ρ), R (probability ρ) or fixed (1 − 2ρ), independently. A product of affine forms on disjoint supports then has cut rank ≤ 2^{split}, where split counts the forms meeting both L and R. E[split] ≤ φ(ρ)ρN, with φ(ρ) = sup_a f_ρ(a)/(aρ), f_ρ(a) = 1 − 2(1−ρ)^a + (1−2ρ)^a, and **φ(ρ) ≤ g*/(1 − ρ)**. split is a sum of independent indicators, so Chernoff applies. | proved |
| T2 | g* is the limit of φ(ρ) as ρ → 0, and the method cannot beat it. For fixed roles of densities (ρ, ρ), a random product of forms of size ⌈u*/ρ⌉ has expected split ≈ g*ρN. φ(1/2) = 1/2 recovers R5's threshold. | proved |
| D3 | **Depth three, char ≠ 2, no Conjecture T.** Let H be a multigraph with n edges and odd charge, whose cut at every vertex set of size ⌊\|V\|/2⌋ is ≥ νn. Suppose ν > (1+η)(g*/(1−ρ) + ε) + (H₂(ν) + 3·2^{−t})/t. Then the full-selector spread lift of Tseitin(H) by h_r, on a decoy-padded pool of (1+η)tn/ρ bits, needs top fan-in 2^{Ω(n)} in multilinear-ΣΠΣ-IPS_LIN over every field of characteristic ≠ 2. | proved |
| D3a | **Random Δ-regular H, Δ ≥ 81**, has ν ≥ 1/2 − √(ln 2/Δ) > g* (Bollobás). Explicit non-bipartite Ramanujan H, Δ ≥ 116, has ν ≥ 1/2 − √(Δ−1)/Δ > g*. Examples: Δ = 300 random, t = 256, gives s ≥ 2^{0.61n}/poly(n); LPS with Δ = 198 gives 2^{0.12n}/poly(n). | proved; computed (constants) |
| D3b | **Linear size, constant width.** The same holds with random constant-degree selector lists (positions miss a random small set only rarely) and ⌊ε′n⌋ inactive gadgets. That gives CNFs with O(N) clauses of width O(1) needing top fan-in 2^{Ω(N)}. | proved |
| D4 | **Bounded-support factors, every field.** Take IPS_LIN coefficients that are sums of products of polynomials on disjoint supports of size ≤ β (any multilinear β-juntas). The weighted split is ≤ βρ·ρN. So **any** robust base with linear NS degree works, including random 3-CNF over every field: top fan-in 2^{Ω(N)}. | proved |
| T3 | **Conjecture T₂ (char 2).** Some CNF family with poly(n) clauses has NS_{F₂} ≥ (g* + γ)n. With it, D3 holds over every field. Conjecture T itself (ν > 1/2) is no longer needed for depth three. | conjecture |
| fix | R5's sentence "the threshold 1/2 is exactly where the method stops" is true for uniformly random balanced partitions of the whole pool. Once the pool may be restricted to two small sets, the threshold is g*. | fixed |
| item 3 | Tseitin on graphs of maximum degree 4 or 5 has ν ≤ 0.161 or 0.195 (relays 15/16 with R6), far below g*. Degree ≥ 81 suffices (random), so the crossing degree lies between 6 and 81. File `04`. | proved |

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

**T2 (the method stops at g*).** proved for the expectation. Fix any roles with |L| = |R| = ρN. Partition the N variables uniformly at random into forms of size a. The expected split is (N/a)·P[a random a-set meets L and R], which equals f_ρ(a)N/a up to 1 + O(a/N). At a = ⌈u*/ρ⌉ this is g*ρN(1 − O(ρ)). Taking e^{δN} independent random products and a union over the at most 3^N role patterns, every pattern has some product with split ≥ (g* − o(1))ρN. So no choice of two sets of density ρ (random or not) gets below g*·ρN against all multilinear ΣΠΣ formulas of exponential top fan-in. At ρ = 1/2, φ = 1/2 (forms of size 2 and 3), which is R5's threshold.

computed (`split_threshold.txt`):

| ρ | 0.5 | 0.25 | 0.1 | 0.05 | 0.01 | 0.003 | 0.001 |
|---|---|---|---|---|---|---|---|
| φ(ρ) | 0.50000 | 0.44531 | 0.42046 | 0.41361 | 0.40850 | 0.40763 | 0.40739 |
| worst a | 2 | 5 | 13 | 25 | 126 | 419 | 1257 |

A Monte Carlo over N = 200 000 (forms of one size, i.i.d. roles) matches f_ρ(a)/(aρ) in every case tried: ρ = 0.01 at a = 126, 20, 2; ρ = 0.25 at a = 5; ρ = 0.5 at a = 2.

## 3. The theorem (D3)

**Construction.**

- H: a connected multigraph with n edges, maximum degree Δ, and odd total charge. C = Tseitin(H) as a CNF, with m ≤ |V|2^{Δ−1} clauses of width ≤ Δ.
- ν := min over W ⊆ V with |W| = ⌊|V|/2⌋ of |δ_H(W)|/n.
- Choose t ≥ 2, r = 2^t − 1, ρ ∈ (0, 1/2) and η, ε > 0.
- **Pool:** P = ⌈(1+η)tn/ρ⌉ bits. This is about 1/ρ times larger than needed; the extra bits are decoys.
- **Full raw selectors:** b = ⌈log₂(P + 2)⌉ bits per position, any pool bit or either constant.
- F = Spread(C, h_r, full), as in `01` §2. It has N = P + 2tnb = O(n log n) variables and m_F ≤ m·2^{2tΔb}·4^{tΔ} = poly(n) clauses of width ≤ 2tΔ(b+1) = O(log n).

**Theorem D3.** proved. Let F be a field of characteristic ≠ 2, and write φ̄ = g*/(1 − ρ). Suppose

  ν > (1+η)(φ̄ + ε) + (H₂(ν) + 3·2^{−t})/t.

Then for n ≥ n₀(t, ρ, η, ε), every multilinear-ΣΠΣ-IPS_LIN refutation of F over F has top fan-in

  s ≥ min{ exp(ε²(1+η)tn/(2φ̄ + ε))/(4m_F),  2^{n[tν − H₂(ν) − 3·2^{−t} − (1+η)t(φ̄+ε)] − 1}/(m·4^{tΔ}) } = 2^{Ω(n)}.

*Proof.*

- **Roles.** Give the pool bits i.i.d. roles as in T1. With probability ≥ 1 − 2e^{−Ω(η²tn)}, both |L| ≥ tn and |R| ≥ tn, since E|L| = ρP ≥ (1+η)tn.
- **Splits.** There are at most s·m_F products, over all clause indices. By T1.4, with ρP ≥ (1+η)tn, some product has split ≥ (φ̄ + ε)ρP with probability ≤ s·m_F·exp(−ε²(1+η)tn/(2φ̄+ε)). If s is below the first term of the minimum, both good events hold for some roles. Fix them.
- **Selectors (R2).** Route the tn A-positions injectively into L and the B-positions into R; full selectors allow any routing. Set the selectors to these raw codes. Set every unused pool bit to 0: every fixed-role bit, and every L- or R-bit not used. By L2 (`01` §2, J = ∅), F|ρ = C⋄h_r, aligned across the used bits. At most m·4^{tΔ} clause indices are live.
- **Upper bound per coefficient (R1).** After substituting selectors and decoys, each g_c becomes a multilinear ΣΠΣ in the used bits with ≤ s products. Fixing variables does not raise split (T1.1). So rank_{L,R} g_c|ρ ≤ s·2^{(φ̄+ε)ρP}.
- **Lower bound.**
  - Over F with characteristic ≠ 2, NS_F(C) ≥ νn. Use RestrictionReview §7's degree lemma with p = 2, or round five's R6: NS_CNF ≥ tcw ≥ the cut at the moment a toggle walk has ⌊|V|/2⌋ vertices.
  - L1 (`01` §1) gives Σ_{live c} rank ≥ B(n, ⌈νn⌉, r).
  - Since ν ≥ 1/(r+1), the estimate of `01` §3 gives log₂ B ≥ n[ν log₂ r − H₂(ν)] ≥ n[tν − H₂(ν) − 3·2^{−t}], using log₂(2^t − 1) ≥ t − 2^{1−t}/ln 2.
- **Compare.** m·4^{tΔ}·s·2^{(φ̄+ε)ρP} ≥ 2^{n[tν − H₂(ν) − 3·2^{−t}]}, and ρP ≤ (1+η)tn + 1. ∎

**Why this does not contradict R3.** The restricted CNF has m′ = O(n) live clauses and a = tn bits per side. R3 forbids near-full rank, which multilinear formulas via Raz would need. Here a constant fraction ν·a of the full rank is enough, because the products lose a constant fraction φ̄ too. D3 sits exactly in the room R3 leaves.

## 4. Bases that cross g* (D3a)

**Corollary D3a.** proved.

1. **Random Δ-regular H, Δ ≥ 81.** Bollobás (1988) gives isoperimetric number i(H) ≥ Δ/2 − √(Δ ln 2) w.h.p. So a set of size ⌊|V|/2⌋ has cut ≥ (Δ/2 − √(Δ ln 2))⌊|V|/2⌋, and ν ≥ 1/2 − √(ln 2/Δ) − O(1/|V|). This exceeds g* exactly when Δ ≥ 81.
2. **Explicit.** A non-bipartite Δ-regular graph with second eigenvalue λ has |δ(W)| ≥ (Δ − λ)|W||V ∖ W|/|V|, so ν ≥ (1 − λ/Δ)/2 − O(1/|V|). Ramanujan graphs (λ ≤ 2√(Δ−1)) give ν ≥ 1/2 − √(Δ−1)/Δ, which exceeds g* for Δ ≥ 116. For LPS graphs with Δ = p + 1: p = 197 gives ν ≥ 0.4291, and p = 1021 gives ν ≥ 0.4687.
3. In both cases D3 applies with ρ, η small, t large and ε balanced.

computed (`d3_constants.txt`; ρ = η = 10⁻³, t ≤ 256, ε chosen to balance the two terms; exponent in bits per edge):

| base | ν ≥ | t | ε | s ≥ 2^{(·)n}/poly |
|---|---|---|---|---|
| random, Δ = 100 | 0.4167 | 256 | 0.0048 | 0.0104 |
| random, Δ = 300 | 0.4519 | 256 | 0.0375 | 0.611 |
| random, Δ = 1000 | 0.4737 | 256 | 0.0564 | 1.348 |
| LPS, Δ = 198 | 0.4291 | 256 | 0.0167 | 0.124 |
| LPS, Δ = 1022 | 0.4687 | 256 | 0.0522 | 1.160 |

The constants are existence constants. The CNF has clauses of width 2tΔ(b + 1), about 10⁵·log n, and polynomially many clauses with a large fixed exponent.

## 5. Linear size and constant width (D3b)

**Corollary D3b.** proved. Keep H from D3a (char ≠ 2), and fix ρ, η, ε, t as there plus a small ε′ > 0. Let the pool be P = ⌈(1+η)tn/ρ⌉, and let each position choose Δ_Γ ≥ 24(1+η)t/(ρηε′) pool bits independently and uniformly, with raw codes of b = ⌈log₂(Δ_Γ + 2)⌉ bits. W.h.p. over Γ, F = Spread(Tseitin(H), h_r, Γ) has:

- N = P + 2tnb = O(n) variables and O(n) clauses of width 2tΔ(b+1) = O(1);
- top fan-in 2^{Ω(N)} for every multilinear-ΣΠΣ-IPS_LIN refutation over every field of characteristic ≠ 2.

*Proof.*

- **Matching into random sets.**
  - Condition on (1 + η/2)tn ≤ |L| ≤ 2ρP. If more than ε′n/2 A-positions fail to match into L, König–Ore gives S with |S| > ε′n/2 and T = N(S) ∩ L with |T| < |S| ≤ tn.
  - All choices of S then land in a set of size ≤ P − |L| + tn ≤ P(1 − ηρ/(3(1+η))).
  - Union over S (2^{tn}) and T (2^{2ρP}). For the stated Δ_Γ, E_Γ P_L[fail] ≤ e^{−n}. So some Γ fails on at most a quarter of role draws; a random Γ does so w.h.p. Same for B into R.
- **Robust base.**
  - Inactive gadgets J, enlarged to |J| = ⌊ε′n⌋, are pinned as in L2.
  - For d-regular H with spectral gap Δ − λ, every component of H − J other than the giant U satisfies |δ_H(C)| ≥ (Δ − λ)|C|/2, and those edges lie in J. So |V ∖ U| ≤ 4|J|/(Δ − λ).
  - Hence a set W ⊆ U with |W| = ⌊|U|/2⌋ has |δ_{H[U]−J}(W)| ≥ (Δ − λ)|W||V∖W|/|V| − |J| ≥ (ν − O(ε′))n. The O(ε′) depends only on Δ/(Δ − λ).
  - NS(C|ρ_J) ≥ (ν − O(ε′))n′ by the same degree lemma, after pushing the odd charge into U.
- **Rest.** The rest of D3's proof is unchanged. The number of live clauses is O(n). ∎

## 6. Bounded-support factors over every field (D4)

**Model.** IPS_LIN coefficients g_c = Σ_{i≤s} Π_j Q_{ij}, where for each i the Q_{ij} are multilinear polynomials on pairwise disjoint supports of size ≤ β. This is depth-four multilinear ΣΠ(ΣΠ) with bottom support ≤ β, that is, sums of products of β-juntas.

**Corollary D4.** proved. Let C be any (ε′, δ)-robust CNF over F with linear NS degree. Examples: random 3-CNF over every field (P3, `01` §6), or the guarded graph base of RestrictionReview §7. Take ρ ≤ δ/(8β) and the full-selector (or L4-type sparse) spread lift with a decoy pool of (1+η)tn/ρ bits. Then every such refutation over F has s ≥ 2^{Ω(n)}.

*Proof.*

- A factor Q on X has rank_{L,R} ≤ 2^{min(|X∩L|, |X∩R|)}.
- With independent roles, E[min(|X∩L|, |X∩R|)] ≤ E[|X∩L|·1{X∩R ≠ ∅}] ≤ |X|ρ·(|X|−1)ρ ≤ βρ²|X|. Summed over the factors this is ≤ βρ·ρN.
- The per-factor terms are independent and bounded by β/2, so Hoeffding gives concentration.
- The lifted measure is ≈ 2^{tδn}. The split side is ≈ 2^{(βρ + ε)(1+η)tn} ≤ 2^{(δ/8 + ε)(1+η)tn}. Choose ε ≤ δ/8 and t ≥ 4H₂(δ)/δ. ∎

This covers every field, through random 3-CNF, for this depth-four class. Products of forms of unbounded support (depth three) are where g* enters, and where the base must have large ν.

## 7. Characteristic 2 and the status of Conjecture T (T3)

- In characteristic 2, Tseitin mod 2 has NS degree O(Δ), so D3 needs another base.
- The mod-3 graph system of RestrictionReview §7 with a 2-bit encoding has raw NS degree ≥ the half-cut in edges. That is only ν_raw ≥ 1/4 relative to its 2|E| raw variables, and the natural upper bound is ≈ 1/2.
- **Conjecture T₂.** conjecture. Over F₂ (or any field of characteristic 2) some family of CNFs with poly(n) clauses has NS degree ≥ (g* + γ)n. A natural candidate is the mod-3 system on high-degree expanders: its raw degree should be about twice its edge support, giving ν_raw → 1/2.
- **Conjecture T** (ν > 1/2) is no longer needed for depth three in characteristic ≠ 2. It remains the threshold for balanced random partitions of the whole pool. Those are what Raz's method uses for multilinear formulas, and R3 blocks that route for injective lifts anyway.

## 8. Where it sits

- The fragment is multilinear depth-three IPS_LIN (sums of products of affine forms on disjoint supports) for CNFs. It is a special case of the first open problem in Hakoniemi–Limaye–Tzameret's §1.3: constant-depth IPS with low individual degree, here degree 1 and depth 3, in the linear-in-placeholders version.
- Public constant-depth multilinear IPS lower bounds I know of are for knapsack-type algebraic instances, not CNFs: Govindasamy–Hakoniemi–Tzameret FOCS'22, and Elbaz–Govindasamy–Lu–Tzameret arXiv 2506.17210 over finite fields. The latter abstract states a transfer to CNFs only from non-multilinear constant-depth IPS lower bounds.
- The method here is restriction plus the rank measure M1, not the functional method.
- Checkers should compare D3 with those papers and with Forbes–Shpilka–Tzameret–Wigderson. No priority claim.

## 04. Cutwidth and the toggle-cutwidth theorem; G1-core on the md20 tops; dense lifts


## 1. What relays 15 and 16 give for R6 (item 3)

**Sources** (read in place): the consolidated note `…/Project-Hopper Math/science/degree-cuts-20261221/README.md` (SHA256SUMS digest cc9101f1…). It gives cutwidth ≤ 0.321996332N + O(N/log²N) for maximum degree 4, and ≤ 0.486368013N + O(N/log²N) for maximum degree 5, with N vertices. The bisection bound for degree 4 is (38701/120000)N + O(N/log²N). These are internal results, cited, not re-checked here.

**Round five's R6.** For connected H with maximum degree Δ and odd charge, over characteristic ≠ 2:

- NS_±(Tseitin(H)) = tcw(H);
- bisection(H) ≤ tcw(H) ≤ cutwidth(H);
- tcw ≤ NS_CNF ≤ tcw + ⌊Δ/2⌋.

**Proposition CW.** proved, from R6 and the cited cutwidth theorem. Let H be a loopless multigraph on N vertices with n edges, N large.

1. **Δ ≤ 4.** NS_±(Tseitin(H)) ≤ 0.322N and NS_CNF ≤ 0.322N + 2. For 4-regular H (n = 2N), ν := NS_CNF/n ≤ 0.161 + o(1).
2. **Δ ≤ 5.** NS_± ≤ 0.4864N and NS_CNF ≤ 0.4864N + 2. For 5-regular H (n = 5N/2), ν ≤ 0.1946 + o(1).
3. **Lower side (random regular).** bisection ≤ tcw ≤ NS_CNF, and Bollobás's isoperimetric bound gives bisection ≥ (Δ/4 − √(Δ ln 2)/2)N. So:
   - random 4-regular: ν ∈ [0.0837, 0.161];
   - random 5-regular: ν ∈ [0.1277, 0.1946].
4. **Carving side.** A linear order gives a caterpillar carving, so carving width ≤ max(cutwidth, Δ). On degree-4 graphs every carving-side quantity of rounds two to four (carving width, and the P* window ⌊cw/2⌋ + 1) is therefore ≤ 0.322N + O(1).

**What this means on the ladder.**

- **Depth three (`03`).** The threshold is now g* ≈ 0.4073, and the old one was 1/2. Tseitin on maximum degree ≤ 5 is far below both: ν ≤ 0.195. So D3 needs high degree. The crossing degree Δ* of random Δ-regular Tseitin lies in **6 ≤ Δ* ≤ 81**: the lower end from Proposition CW, the upper from Bollobás (`03` §4).
  - idea: if tcw ≈ bisection asymptotically, the Dembo–Montanari–Sen formula bisection ≈ (Δ/4 − P*√Δ/2)N, with P* ≈ 0.7632, puts Δ* near (P*/(1/2 − g*))² ≈ 68.
- **Rung three (L6).** A degree-4 Tseitin base has δ ≤ ν ≤ 0.161. The per-pool-bit rate of any aligned h_r-lift of it is ≤ ν/2 + O(1/t) ≤ 0.081 + O(1/t) (R4′). Bounded-degree Tseitin is a fine base for rung three, but a poor one for rate.
- **The gap tcw versus bisection.** The new bounds bracket tcw on degree 4 from above only through cutwidth. The bisection bound of relay 15 is an upper bound on the lower end of R6's window, not on tcw. Whether tcw(H) = bisection(H) + o(N) for random bounded-degree H is open (conjecture). The 12 small graphs of round five (prism and one random graph have bisection < tcw) say nothing about asymptotics.

## 2. G1-core: the md20 tops (computed)

Round five reduced completeness of the exact Tseitin PC-degree formula to G1-core (`F/round5/03` C5). The md20 tops are the n = 20, m = 39, Δ = 4 graphs of round four's list with lo = 5 > Δ on the carving (top) side. They ran this round on Fleet (`g1_md20_tops.log`; the light lean-formal route, about 20 s per graph).

| graph | d | points | sets with f ≤ 2d−3 | G1 instances | failures |
|---|---|---|---|---|---|
| md20 #1 (cw 8, PC 6) | 5 | 667 928 | 178 | 93 966 | **0** |
| md20 #4 (cw 8, PC 6) | 5 | 667 928 | 170 | 90 048 | **0** |
| md20 #9 (cw 8, PC 6) | 5 | 667 928 | 244 | 208 752 | **0** |
| md20 #12 (cw 9, PC 6) | 5 | 667 928 | 240 | 198 624 | **0** |
| md20 #18 (cw 8, PC 6) | 5 | 667 928 | 236 | 190 416 | **0** |

None of the five is refuted at d = 5, which agrees with round four's PC = 6. The other md20 tops have lo = 4 = Δ and are outside G1's regime (d > Δ). With round five's Q4 and six reg4 tops, G1, and hence G1-core, now holds on 12 tops: 0 failures in about 1.06 million instances.

**G1-core: status.** conjecture, not proved this round. One structural observation does hold. proved: in every G1-core instance, the witness h ∈ x ∩ y′ needed by C3's second case lies in p ∩ δW and outside y. So the composition that would prove G1-core must use an edge of δW that the core x already contains. A proof must open the derivation of (x, X_c) at the step where h entered the core. This sharpens round five's "induction on how cores are born" to "induction on the step where h ∈ x ∩ δW was created". That step is not carried out here.

## 3. Dense lifts (R9) after this round

- Rung four (multilinear formulas, via Raz) needs near-full rank on the restricted cut. R3 rules that out whenever the restricted formula has O(n) live clauses. That covers every injective lift, including all of D3's.
- Restricting to two small random sets (`03`) does not change this. Raz's bound for the restricted formula on L ∪ R is S·2^{|L∪R|/2 − |L∪R|^{δ}}, so the measure must still be within 2^{|L|^{δ}} of 2^{|L|}.
- The R9 matrix lift (each Alice block shared by about a gadgets) is still the only shape R3 allows.
- **Image matrices.** proved. The matrices z_uv = [x_u = y_v ∈ [r]] are exactly those that, after permuting rows and columns, are block-diagonal with at most r all-ones blocks, plus zero rows and zero columns. Two nonzero rows are equal or disjoint, and the same for columns.
- **A candidate base.** idea. "Z is a permutation matrix": each row has a 1 (width a), and no two 1s share a row or a column (width 2). On images a permutation matrix needs a blocks of size 1×1, so this base is unsatisfiable on images exactly when r < a. It is the pigeonhole principle with a pigeons (rows) and r holes (values), seen through the lift.
- Whether it has a witness of rank ≈ r^a against clause-restriction ranks 2^{o(a)} is the open question for rung four by this route. No base was proved this round.
