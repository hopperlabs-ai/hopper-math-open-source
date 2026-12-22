> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-16.md#x07).

# Wilson block windows and the continuum gap

A block estimate can be strong on a selected field region and useless after averaging over the complement. If an error is bounded by a on that region and by b elsewhere, unconditional control still costs up to b times the exceptional probability. We trace where that price must remain uniform as volume and scale change. The block calculations below support individual implications. The continuum construction and mass gap remain open.

## CHAIN: the Yang–Mills chain after round six

Yang–Mills bridge, 21 December 2026. This file replaces `../round5/CHAIN.md`.
- Links C0–C18 keep their numbers.
- Links new or changed in round six are marked **(r6)**. Their files are `01`–`04` in this folder.
- Every link carries exactly one tag.

## The shortest list of open statements that implies the mass gap

Target C0: a volume-uniform transfer-matrix gap for 4D SU(2) Wilson at a given β. By C18 (Theorem X), C0 follows
from the four statements below. **(r6)** (I) is replaced by the direct form (I′), and (W) is restated in the
gauge-free fibre.

1. **(A) AF′** (C14). Starting from β, the blocked couplings reach the window after finitely many b = 2 steps.
   - Number needed: per-step one-loop shifts above 0, with a non-universal total κ∞ < ∞.
   - Measured shifts all exceed `8b₀ ln 2 = 0.2575`. **(r6)** `δ^{(6)} = 1.91 ± 0.01` (file 04); the 1/b law of
     round five is not confirmed.
   - Not needed for β ≤ 2.25, where two steps reach the interface (item 4).
2. **(W) Window ULC, gauge-free form** (C17′; **(r6)** file 01 §3–§6). `ess sup_z θ(z) ≤ θ_W < 1` for the b = 2
   fibre in which time links are sites and the residual gauge is quotiented out, at every scale before K\*.
   - Number needed: any θ_W < 1 (finitely many scales).
   - Rigorous: only for β < 0.1423 (single-site fibre, Perron weights).
   - Measured: local θ ≈ 0.05–0.08 at β = 2–12. Gaussian top mode `θ_free = 0.18`.
   - **(r6)** In sup-over-boundary Dobrushin form with 2×2×2 cells it is false at β ≥ 1.2 (file 01 §2). It must be
     proved in a typical-boundary (annealed) form at the fine scale.
   - At the once-blocked scale (β₁ = 0.30 from β = 2.0, 0.64 from β = 2.25) the true cell constant is estimated
     below 1 (0.26 at 0.5, 0.69 at 1.0). There a computer-assisted cell inequality is plausible.
3. **(S) Small-field fibre convexity** (C15(i); **(r6)** file 02). Needed only on the deep-ultraviolet part of (A).
   - Number needed: `λ_min ≥ λ₀ − cF > 0`.
   - Proved: Theorem FS, `c = 1.81 + c_cov`. Computed: c_cov ≤ 0.03. Conditional threshold: F < 0.096 (proved
     part plus Conjecture CV). Computed threshold: F_c ≈ 0.32.
4. **(I′) The interface as a direct Dobrushin sum** (C16; **(r6)** file 03). At the scale K\* where the chain
   switches to strong coupling, the coarse conditional laws satisfy a tilted single-link Dobrushin bound
   `α_r < 1` in temporal gauge. By Theorem D′ with single-site boxes, this is a hypothesis of a proved theorem.
   - Number needed: `α_r < 1`.
   - First-order values at b = 4 (K\* = 2), through six-link loops: 0.15 ± 0.09 (β = 2.0), 0.19 ± 0.04 (2.25),
     2.35 ± 0.05 (2.5).
   - From β = 2.5 the interface moves to K\* = 3 (b = 8).

**For β ≤ 2.25 the list shortens to:**
- (W) at the fine scale (β ≤ 2.25) and at the once-blocked scale (β₁ ≤ 0.64);
- (I′) at K\* = 2, with `α₁ ≈ 0.2` through six links. At β = 2.0 every coarse loop is below 2·10⁻⁴.

**What changed in the list (r6).**
- Round five's (I) in (X\*_w) form, `(14r + 1)‖Ψ‖_r < 0.0244` at K\* = 2 from β = 2.5, is false. The coarse
  rectangle alone gives `‖Ψ‖_r = 0.78`, a factor of 33 (file 03 §2).
- The direct sum charges each incidence its exact TV influence, `C(β_X) ≈ 0.424β_X`, which for the rectangle is
  about 80 times less than (X\*_w). It still fails at β = 2.5, because there are 72 chairs and 24 twisted hexagons
  per link with couplings near 0.01.
- Round five's "two steps suffice for β ≤ 2.68 by plaquette matching" is replaced by "β ≤ 2.25". Plaquette
  matching sees only the plaquette term.
- C3″ in Dobrushin form holds only below 0.09–0.13 and fails above about 1.2. It is off the list.

## Status at the end of round six

**Theorems (unconditional).**

| link | statement | where |
|---|---|---|
| C1–C5, C3′, Lemma T | exact reductions; Theorem M; localised C3′ | rounds one–five |
| C7, C7′, C8, C8′ = Theorem L\* | strong coupling; `C(β) = L₁/I₁`, β\* = 0.168578527 | rounds two, four |
| C9, C9″ | Theorem D, D′, Lemma R; star box | rounds two, four |
| C11, C13, Theorem C, Theorem O | Loewner-Lipschitz θ; neutral tadpole; one-loop composition; no box contraction for the unblocked Gaussian | round four |
| Theorem F(a), F(b), Prop. FB, Prop. NO | fibre gap `(3 − √7)/2` at θ = 0, ≥ 0.1765 for all θ; flat backgrounds; non-convexity at F = 0.35 | rounds four, five |
| Lemma R_w, (X\*_w), polymer corollary | weighted Lemma R; perturbative strong-coupling end | round five |
| **Theorem B, Prop. B1, B2 (r6)** | the 2×2×2 block inequality; its in-cell bound (holds for β < 0.0934, or 0.1251 with pair weight 2); the marginal-TV lower bound | 01 §1–2 |
| **Prop. CF, Cor. CF (r6)** | charged floor: in temporal gauge, `ess sup ρ ≥ W_{1×2}(β) → 1`. In the gauge-free fibre, only coarse-site holonomies carry correlation | 01 §3 |
| **Prop. AN (r6)** | `|E_z Cov(F, G | z)| ≤ ‖F‖‖G‖ E_z Π θ_T(z)` | 01 §6 |
| **Lemmas S1, S2, Theorem FS (r6)** | exact covariant–spin split; spin norm `(cot(π/8)/4) sin(φ_p/2)` per plaquette; `λ_min ≥ cos(F/2)Λ_cov − (3/2)cot(π/8) sin(F/2)` for every background | 02 §1 |
| **Prop. SQ (r6)** | FB plus Lipschitz gives only `λ₀ − C√F` | 02 §2 |
| **(I′) reduction (r6)** | Theorem D′ with single-site boxes applied to the coarse conditional laws replaces (I) + (X\*_w) in Theorem X | 03 §3 |
| C18 | Theorem X | round two |

**Computed.**

| link | statement | where |
|---|---|---|
| **C14, b = 6 (r6)** | all 72 sectors; `δ^{(6)}(k) = 1.85675, 1.71489` at kb = π/3, 2π/3; `δ^{(6)}(0) = 1.91 ± 0.01`; neutral part = `(1 − 6⁻⁴)/4` to 10⁻⁶ | 04 |
| C14 earlier | `δ^{(2)} = 1.137`, `δ^{(3)} = 1.434`, `δ^{(4)} = 1.613` | rounds three–five |
| **Fibre constants (r6)** | single-site Perron 16.5724·C, β\* = 0.14234; cells β\* = 0.09336 (uniform), 0.12506 (pairs ×2) | 01 §1 |
| **True cell constant (r6)** | ≥ 0.26, 0.69, 1.39, 2.17 at β = 0.5, 1, 1.5, 2 (hot boundary); 0.28 at β = 2 (cold) | 01 §2 |
| **(W) at β = 2–12 (r6)** | gauge-invariant one-layer CCA: adjoint 0.05, clover 0.07–0.08, flat from β = 3 to 12; `W_{1×2}` rises to 0.89 | 01 §4 |
| **Vortex persistence (r6)** | `q/p_v = 1.023, 1.005` at β = 5, 6; Conjecture P′ computed on [1, 6] | 01 §4 |
| **Covariant part inert (r6)** | `|Λ_cov − λ₀| ≤ 0.007` for F ≤ 0.35; spin norm in constant backgrounds ≈ 0.97F; effective spin slope 0.37–0.53 | 02 §3 |
| **Two-step action at β = 2.5 (r6)** | `β_eff = 0.0964`, `b_p = 0.0946`; rectangle 0.0054 (two estimators); chair 0.0099; twisted hexagon 0.0106; adjoint −0.0009; `α₁ = 2.35 ± 0.05` | 03 §1–3 |
| **β scan of the b = 4 action (r6)** | `α₁ = 0.15 ± 0.09, 0.19 ± 0.04, 2.35 ± 0.05` at β = 2.0, 2.25, 2.5 | 03 §5 |
| **Polygon counts (r6)** | 6, 114, 2868 self-avoiding polygons of length 4, 6, 8 through an edge of ℤ⁴ | 03 §4 |

**Open (conjectures).**
- C0, the target.
- (A), with κ∞ ≥ 1.24 and the 1/b law back to conjecture status (file 04).
- (W) in gauge-free, typical-boundary form at the fine scale. At the once-blocked scale, the sup-boundary cell
  form, which is estimated true there.
- (S) via Conjecture CV: `Λ_cov ≥ λ₀ − 0.03F`.
- (I′) at K\* = 2 for β ≤ 2.25, including the length-8 shell. (I′) at K\* = 3 for β = 2.5.
- Conjecture P′, now computed on [1, 6].

**Corrections made this round (fixed).**
1. Round five, C17′: "estimated Θ ≤ 0.05 against 9.71, a factor of 200". The local estimate stands, but θ is a sup
   over the slab, and at weak coupling it is at least `θ_free = 0.18`. The factor is about 50 (file 01 §5).
2. Round five, (I) at K\* = 2: "the two-step action within 0.0244 of Wilson at 0.095". It is not. The rectangle
   alone is 33 times the budget, and with chairs and hexagons even the direct sum is 2.35 (file 03).
3. Round five, "two steps suffice for β ≤ 2.68 by plaquette matching". Replaced by β ≤ 2.25 (file 03 §5).
4. Round five, C14: "the 1/b law is settled, `δ^{(6)} = 1.836` predicted". Measured 1.91 ± 0.01. The 1/b law is a
   conjecture again (file 04).
5. Round five, "C3″ is needed only if (W) is proved cell by cell". C3″ in Dobrushin form fails at β ≥ 1.2. Removed.

---

## The chain in one line

Proved:
- C1–C5, Theorem M, Lemma T, the strong-coupling end, and the (I′) reduction;
- the fibre gap at zero field, and the covariant–spin split with the exact spin constant;
- the charged floor, which explains why temporal-gauge contractions fail at weak coupling.

Computed:
- the gauge-invariant fibre correlation is small (≤ 0.08) and flat in β up to 12;
- the 2×2×2 sup-boundary block inequality is false from β ≈ 1.2;
- the two-step action is strongly coupled in the direct Dobrushin sense at β ≤ 2.25 and not at 2.5;
- `δ^{(6)} = 1.91`.

Open:
- (W) at the fine scale in typical-boundary form; this is now the hard core;
- (W) at the once-blocked scale;
- (I′) at K\* = 2 including longer loops;
- (S) and (A) above the window.

## 01. The window inequality: the 2×2×2 block inequality, the charged floor, and (W) at β = 6–12

Yang–Mills bridge, round six, 21 December 2026. SU(2), D = 4, b = 2. Code is in `block/` and `window/`.

Summary.
- **proved** (§1): the block inequality on 2×2×2 fibre cells, stated with an explicit in-cell bound for its
  constant. It holds for `β < 0.0934`, or `β < 0.1251` with pair weight 2. The single-site fibre inequality with
  Perron weights does better and holds for `β < 0.1423`.
- **computed** (§2): a Monte Carlo lower bound for the true cell constant: about 0.26, 0.69, 1.39 and 2.17 at
  β = 0.5, 1, 1.5 and 2. The 2×2×2 block inequality is false from about β = 1.2 on, and false by a factor of at
  least 2 at β = 2. No better estimate of the box response can close (W) at β = 2 with cells. C3″ in Dobrushin
  form is the same inequality and fails in the same place.
- **proved** (§3): the charged floor. In the temporal-gauge fibre, the static residual gauge forces
  `ess sup_z ρ ≥ W_{1×2}(β)`, the temporal 1×2 Wilson loop, which tends to 1. Every temporal-gauge contraction
  (SC.2, cell boxes) is therefore bounded below by a number that tends to 1. In the gauge-free fibre this channel
  averages out exactly, and only functions of the holonomies based at coarse sites carry correlation.
- **computed** (§4): (W) tested on the full lattice at β = 2, 3, 6, 8, 10, 12 in the gauge-free fibre, with
  coarse-site adjoint and clover observables. The calibrated one-layer canonical correlation is 0.05 (adjoint)
  and 0.07–0.08 (clover), flat in β from 3 to 12. Coarse vortices stay memoryless at β = 5, 6.
- **fixed** (§5): round five's "factor 200" in (W). The right comparison is 9.71 against `θ ≥ θ_free = 0.18`.
  The gap is a factor of about 50.
- **idea** (§6): the relay on random contraction thresholds (one paragraph), and the annealed form of (W).

---

## 1. The block inequality on 2×2×2 cells (proved, with computed constants)

**Fibre sites.** This is round two's SC.2 in temporal gauge (`U₀ = 1`):
- spatial links at odd fine times are free sites;
- at even fine times, each coarse pair (`(x, μ)` and `(x + e_μ, μ)` with `x ∈ (2ℤ)³`) is one site, a von
  Mises–Fisher variable in `U₁` with `U₂ = U₁⁻¹V`; the other links are free sites.

**Influence.** By Theorem L\*, changing one plaquette's staple moves a site's conditional law by at most
`C(β) = L₁(β)/I₁(β)` in total variation, whatever the other staples are. So site y influences site x by at most
`C(β)·n(x, y)`, where n counts the plaquettes that contain a link of each. Column sums of n: 14 for a free site,
28 for a pair.

**Boxes.** `V_{t,c}` = the 24 spatial links based in the 2×2×2 spatial cell c at fine time t (21 sites at even t).

**Definition.** For a box V and a site y ∉ V:
- `K_V(y) = sup { W_Ham(γ_V^η, γ_V^η′) : η, η′ agree off y }`, with the Hamming metric on the sites of V;
- `δ_r^cell(β) = sup_y Σ_{V ∌ y} r^{t_V − t_y} K_V(y)`.

**The block inequality.** `(B_cell)  δ_r^cell(β) < 1` for some r ≥ 1.

**Theorem B (proved; round two, Theorem D′ in conditional form).** If (B_cell) holds at β with r > 1, then for
every coarse field z, `ρ(𝔉_{≤0}, 𝔉_{≥n} | z) ≤ C_D r^{−n}`. So (W) holds on the whole slab, uniformly in z. Since
`δ_r^cell` is continuous in r, `δ_1^cell < 1` already gives some r > 1.

**Proposition B1 (proved; in-cell comparison).** If the spectral radius of `C(β)N_VV` is below 1, then

    K_V(y) ≤ 1ᵀ (I − C(β) N_VV)⁻¹ C(β) n_V(y).

*Proof.* This is Dobrushin's comparison theorem inside V. The single-site coefficients are `C·n(x, x′)` for x, x′
in V. The single-site perturbations from changing y are `C·n(x, y)`. The Hamming–Kantorovich distance between the
two box laws is at most the sum of the entries of `(I − C N_VV)⁻¹` applied to the perturbation vector. ∎

**Computed constants** (`block/cell_box.py`, `block/cell_box_weighted.py`; exact linear algebra on 21×21 and
24×24 matrices; thresholds by bisection in C, then in β).

| inequality | constant per unit C | threshold C\* | threshold β\* |
|---|---|---|---|
| cell boxes, uniform weights, r = 1 | Prop. B1 | 0.03960 | **0.09336** |
| cell boxes, uniform weights, r = 1.2 | Prop. B1 | — | 0.09314 |
| cell boxes, pair weight λ = 2 (best of 1, 1.5, 2, 2.25, 3) | Prop. B1 | 0.05303 | **0.12506** |
| single sites, uniform weights | column sum 28 | 0.03571 | 0.08418 |
| single sites, Perron weights | spectral radius 16.5724 | 0.06034 | **0.14234** |

The cell bound from Proposition B1 at fixed β:

| β | 0.10 | 0.15 | 0.1686 | 0.20 | 0.25 | ≥ 0.30 | 2 |
|---|---|---|---|---|---|---|---|
| `δ₁^cell` bound | 1.104 | 2.17 | 2.76 | 4.27 | 10.7 | ∞ (in-cell spectral radius ≥ 1) | ∞ |

At β = 2, `C(2) = 0.693282`. The single-site column sum is 19.41 and the spectral radius 11.49.

**Answer to item 1, first half.** With the in-cell estimate, the 2×2×2 block inequality first holds below
β = 0.0934 (0.1251 with pair weight 2). The single-site fibre inequality with Perron weights is better: it holds
below 0.1423. Cells do not help, because Proposition B1 counts the in-cell interactions with no cancellation.

## 2. The true cell constant is above 1 at β = 2 (computed)

**Proposition B2 (proved).** For any functions `|f_x| ≤ 1` on the sites x ∈ V,

    K_V(y) ≥ W_Ham(γ_V^η, γ_V^η′) ≥ Σ_{x∈V} TV(γ_V^η|_x, γ_V^η′|_x) ≥ Σ_{x∈V} |E^η f_x − E^η′ f_x| / 2.

Any coupling has `P(ξ_x ≠ ξ′_x) ≥ TV` of the marginals at x, and summing over x gives the middle inequality.

**Method** (`block/cell_lower.py`). Temporal gauge, period 4. The box is a 2×2×2 cell at odd time. The boundary
η is Haar ("hot") or the identity ("cold"). Then η′ = η with one outside link y replaced by −y. Take
`f_x = ⟨U_x, e_x⟩`, where e_x is the unit vector along the difference of the two mean 4-vectors. Box laws are
sampled by 3000 parallel heat-bath chains with 60 sweeps. A null run with η′ = η measures the sign-selection
bias, and the net value is the total minus the null.

**Results.** The four boxes that touch y are the two same-slice cells and the cells at t ± 1. The control box
`(2, −2, 0)`, which touches no plaquette of y, sits at the null level each time.

| β | boundary | Σ over the four boxes | null | net lower bound for `δ₁^cell` |
|---|---|---|---|---|
| 0.5 | hot | 0.510 | 0.250 | ≈ 0.26 |
| 1.0 | hot | 0.948 | 0.255 | ≈ 0.69 |
| 1.5 | hot | 1.646 | 0.256 | ≈ 1.39 |
| 2.0 | hot | 2.451 | 0.285 | **≈ 2.17** |
| 2.0 | cold | 0.415 | 0.133 | ≈ 0.28 |

Per box at β = 2, hot boundary: same-slice 0.524 and 0.657, time + 1 0.693, time − 1 0.529, control 0.048.

**Conclusion (computed).** The true cell constant crosses 1 near β ≈ 1.2 (linear interpolation between 1 and
1.5). At β = 2 it is at least 2.17. So the 2×2×2 block inequality in Dobrushin form is false at β = 2, however
well the box response is computed. The failure comes from the sup over boundary conditions. With a cold boundary
the response is 0.28, but the inequality must hold for the worst boundary.

This is round three §6 again, now for the fibre with 2×2×2 boxes. The bad boundaries are atypical for the fibre
measure, so the cure is to average over them, not to enlarge the box (§6).

**C3″.** Localisation for interacting cells, in Dobrushin form, is (B_cell) with cells as sites, so the same
numbers apply. It holds below 0.09–0.13 and fails above about 1.2.

## 3. The charged floor (proved)

**Proposition CF.** Work in the temporal-gauge fibre with coarse data z. Let ℓ be a spatial link `x → x + e`
where neither endpoint is at a coarse spatial site. Let `U = U_ℓ(2T)` and `U′ = U_ℓ(2T + 2)`. Then

    ρ( σ(U), σ(U′) | z ) ≥ | E[ ½ tr(U U′†) | z ] |,

and therefore `ess sup_z ρ ≥ W_{1×2}(β)`, the expectation of the 1×2 Wilson loop that is long in time.

*Proof.*
1. A static gauge transformation g at non-coarse spatial sites preserves `U₀ = 1`. It also preserves every
   coarse link: `V_μ(X) = U_μ(2X)U_μ(2X + e_μ)` changes only at its midpoint, where the two factors cancel.
2. So the conditional law given z is invariant under `U_ℓ(t) ↦ g(x) U_ℓ(t) g(x+e)⁻¹`, applied at all t at once,
   with g(x) and g(x+e) independent in SU(2).
3. On `SU(2) ≅ S³ ⊂ ℝ⁴`, the pair (g(x), g(x+e)) acts as all of SO(4), diagonally on (U, U′). Hence `E U = 0`,
   `E UUᵀ = I/4`, and `E UU′ᵀ` commutes with SO(4), so it equals `aI` with `4a = E⟨U, U′⟩ = E ½tr(UU′†)`.
4. Each quaternion component therefore has correlation `E ½tr(UU′†)` between U and U′, and ρ is at least that.
5. The time links at x and x + e are gauge-fixed to 1, so `½tr(UU′†)` is the 1×2 temporal Wilson loop.
6. The ess sup over z is at least the z-average of this conditional expectation, which is `W_{1×2}(β)`. ∎

**Measured** (full lattice, `window/fibre_adj_mc.py`): `W_{1×2} = 0.25, 0.55, 0.785, 0.84, 0.87, 0.89` at
β = 2, 3, 6, 8, 10, 12.

**Corollary CF.**
1. Any bound that controls all functions of single links in temporal gauge, such as SC.2, Theorem D in
   temporal gauge, or (B_cell), is at least `W_{1×2}(β)`, which tends to 1 at weak coupling.
2. In the gauge-free fibre, time links are sites and the residual gauge is independent at every non-coarse
   space-time site. For f a function of slice 2T and g a function of slice 2T + 2, invariance under the gauge
   group at slice 2T gives `E[fg] = E[(Avg f) g]`.
3. So the slice-to-slice correlation sees only functions invariant under non-coarse gauge: functions of the
   spatial holonomies based at coarse sites, including coarse-site adjoint ("clover") observables. The charged
   channel of item 1 is exactly zero.
4. For weak coupling, (W) must be posed in the gauge-free fibre, and the sites of a Dobrushin bound must be
   gauge-invariant objects.

## 4. (W) at β = 6 to 12 on the full lattice (computed)

`window/fibre_adj_mc.py` (Fleet; log `window/fleet_mc_r6.log`; table `window/fibre_adj_summary.json`):
- For each of nz coarse fields z, the fibre is sampled at fixed z. The coarse drift is ≤ 8·10⁻¹⁴ (pass).
- At each coarse site s, the 12 spatial plaquette holonomies touching s are rebased at s.
- Features:
  - adj9: the imaginary parts of the 3 forward plaquettes;
  - clov36: the imaginary parts of all 12;
  - tr12: the traces;
  - all48: all of these.
- The top canonical correlation between s at coarse time T and at T + 1 is compared with a shuffled null.
- It is converted to a planted ρ by a Gaussian calibration at the same dimension and N:
  - p = 9, N = 16000: ρ = 0, 0.04, 0.06, 0.08, 0.10 read 0.0414, 0.0504, 0.0673, 0.0841, 0.1065;
  - p = 36: ρ = 0, 0.04, 0.06, 0.08, 0.10 read 0.0906, 0.0922, 0.0961, 0.1076, 0.1217.

| β | L | N | `W_{1×2}` (charged) | adj9 (null) → planted | clov36 (null) → planted | tr12 vs null |
|---|---|---|---|---|---|---|
| 2 | 6 | 16000 | 0.255 | 0.0452 (0.0420) → 0.023 | 0.0943 (0.0910) → 0.050 | at null |
| 2 | 8 | 8000 | 0.250 | 0.0618 (0.0592) → 0.026 | 0.1316 (0.1281) → 0.067 | at null |
| 3 | 6 | 16000 | 0.549 | 0.0570 (0.0417) → 0.048 | 0.1028 (0.0908) → 0.072 | at null |
| 6 | 6 | 16000 | 0.785 | 0.0579 (0.0416) → 0.049 | 0.1024 (0.0906) → 0.071 | at null |
| 8 | 6 | 16000 | 0.838 | 0.0579 (0.0420) → 0.049 | 0.1026 (0.0910) → 0.071 | at null |
| 8 | 8 | 8000 | 0.836 | 0.0724 (0.0600) → 0.048 | 0.1366 (0.1284) → 0.081 | at null |
| 10 | 6 | 16000 | 0.867 | 0.0588 (0.0415) → 0.050 | 0.1031 (0.0908) → 0.072 | at null |
| 12 | 6 | 16000 | 0.892 | 0.0591 (0.0420) → 0.050 | 0.1045 (0.0912) → 0.075 | at null |

**Reading.**
- The gauge-invariant local correlation is small and flat in β from 3 to 12: about 0.05 (adjoint) and
  0.07–0.08 (clover).
- The charged channel `W_{1×2}`, which temporal gauge would see, climbs to 0.89.
- Nothing in the data looks like the hidden variable of the round-three chain model.
- The local value at weak coupling is consistent with the Gaussian fibre. A local linear observable sees only part
  of the extended top mode.

**Vortex persistence at β = 5, 6** (`window/vortex_mc.py`, L = 16, 300 configurations):
- β = 5: `p_v = 0.0364`, `q/p_v = 1.023` (about 5000 events, ±0.014);
- β = 6: `p_v = 0.0160`, `q/p_v = 1.005` (about 950 events, ±0.03).

The fit `p_v ≈ 2.3e^{−0.82β}` from [2.5, 4] predicts 0.038 and 0.0168. Conjecture P′ is now computed on [1, 6].

## 5. Correction (fixed)

Round five, C17′: "estimated Θ ≤ 0.05 against the rigorous 9.71, a factor of 200". The local estimate stands
(§4). But θ in (W) is a sup over all functions of the slab. At weak coupling it is at least the Gaussian value
`θ_free = 0.1795` per b = 2 layer (BRIDGE.md, 4D Maxwell), which is carried by extended modes. The honest
comparison is 9.71 against about 0.18–0.2, a factor of about 50.

## 6. The relay, and the annealed window (idea)

**Does the relay's method bear on my contraction estimates?** Not its machinery, but its lesson does.
- **Why the machinery does not transfer.** The relay studies the law of `Σ ±Π λ_k` with independent scalar
  contractions. Its tools are the Fourier transform of an infinite product and geometric-mean thresholds from the
  ergodic theorem. They need independence and scalar linearity. My one-layer constants `θ_T(z)` are maximal
  correlations of a Markov chain in a correlated random environment (the coarse field), and what I need is a decay
  rate, not the regularity of a law.
- **What does carry over.** The almost-sure size of `Π_T θ_T(z)` is set by the geometric mean `exp E log θ`, not
  by the sup. Moment statements sit strictly between the two: the threshold for `E Π θ_T` is the pressure
  `lim n⁻¹ log E Π θ_T`, not ess sup θ. Endpoints fail.
- **Consequence for (W).** Theorem M uses ess sup_z, an L^∞ statement, because a test function can localise on
  bad z. The mass gap needs only decay for local bounded observables: by the spectral theorem, decay at rate m on
  a dense set of local functions gives gap ≥ m. So the relay's distinction points to an annealed (W) in which
  only a large-deviation rate of bad layers enters.

**Proposition AN (proved, time direction).** Let F be a bounded function of the fine field at layers ≤ 0 and G a
bounded function at layers ≥ n. Then

    Cov(F, G) = E_z[Cov(F, G | z)] + Cov(E[F|z], E[G|z]),
    |E_z Cov(F, G | z)| ≤ ‖F‖_∞ ‖G‖_∞ E_z[ Π_{T=0}^{n−1} θ_T(z) ].

*Proof.* Given z, the layers form a Markov chain (Lemma C). The maximal correlation across a Markov chain is at
most the product of the one-step maximal correlations. ∎

**The catch.** θ_T(z) is the maximal correlation of a whole slab. In infinite volume it is a spatial sup (Lemma T)
and equals ess sup again, so annealing in time alone does not help. The annealed window must also be annealed in
space. There are two sups to remove.
- **The sup over coarse data z.** Disagreement percolation (van den Berg–Maes) at fixed z handles it. Site x is
  open with probability `p_x(z)`, and the bound is then averaged: `E_z P_z(open path from supp F to supp G)`.
  This needs the annealed percolation to be subcritical. Coarse vortices are z-measurable and memoryless (§4), so
  the bad sites are sparse.
- **The sup over fibre boundary conditions.** This one stays in `p_x(z)`, and §2 shows it is the real obstruction
  at β = 2: 2.17 for a hot boundary against 0.28 for a cold one. Removing it needs a coupling in which the
  boundary is itself in equilibrium, so that weak mixing holds for typical boundaries (in the style of
  Martinelli–Olivieri) rather than for all of them. Stated for the gauge-free fibre, with the coarse-site
  holonomies of §3 as the sites, this is the form of (W) that the data of §2 and §4 support at β = 2.

## 02. The fibre in a small field: the covariant–spin split

Yang–Mills bridge, round six, 21 December 2026. SU(2), D = 4, b = 2. This continues round five's file 02 (same
operator, notation and code base). Code: `fibre/cov_split.py` (log `fibre/cov_split_run.log`) and
`fibre/cov_ray.py` (`fibre/cov_ray.json`).

Summary.
- **proved** (§1, Theorem FS). For every background U, constant or not, with all plaquette angles ≤ F:

      λ_min[H(U) + D_U D_U* + t C_Uᵀ C_U] ≥ cos(F/2) · Λ_cov,t(U) − (3/2) cot(π/8) · sin(F/2).

  Here `Λ_cov,t(U)` is the bottom of the covariant operator `¼ d_Uᵀ d_U + D_U D_U* + t C_Uᵀ C_U` on the fibre. The
  spin constant is exact per plaquette: the spin Hessian has norm `(cot(π/8)/4) sin(φ_p/2) = 0.60355 sin(φ_p/2)`.
  Summed over the 6 plaquettes of a link this gives `c_spin = (3/4) cot(π/8) = 1.8107` per unit F (for small F).
- **proved** (§2, Proposition SQ). Proposition FB combined with operator-Lipschitz continuity cannot give a bound
  linear in F. A configuration whose plaquette angles are ~F can be at sup-distance ≥ c√F from every pure gauge.
  So FB plus Lipschitz gives at best `λ₀ − C√F`. A linear bound has to use the split.
- **computed** (§3). The covariant part is almost inert: `|Λ_cov − λ₀| ≤ 0.007` up to F = 0.35 on every ray and
  background tested. The whole observed slope, 0.37–0.55 per unit F, is the spin term. Its effective coefficient
  is 0.37–0.53, against the rigorous 1.81. The spin operator's actual norm in constant backgrounds is about
  0.97F, so the rigorous constant loses a factor of 1.9 to incoherence between plaquettes and another factor of 2
  to misalignment with the bottom mode.
- **conjecture** (§4, CV). `Λ_cov,t(U) ≥ λ₀ − 0.03F` for F ≤ 0.35. With Theorem FS this gives
  `λ_min ≥ λ₀ − 1.84F`, positive for `F < 0.0962`. With `Λ_cov ≥ λ₀` exactly, the threshold would be 0.0977.
- **Answer to item 2.** The requested bound `λ_min ≥ (3 − √7)/2 − cF` holds with `c = 1.81 + c_cov`. Here 1.81 is
  rigorous and exact for the method, and `c_cov ≤ 0.03` is computed. It cannot come from Proposition FB alone (§2).

---

## 1. Theorem FS: the split (proved)

**Setting.** Round five's file 02 §1:
- left perturbations `U_l → exp(iX_l·σ/2)U_l`, `X_l ∈ ℝ³`;
- action per plaquette `f_p = 1 − ½ Re tr U_p`;
- fibre tangent space `ker C_U`, residual gauge `D_U`, penalised operator `P_t(U) = H(U) + D_UD_U* + tC_UᵀC_U`.

**Lemma S1 (exact second-order form).** Let the plaquette word be `U_p = U₁U₂U₃†U₄†` and write
`U_p = exp(iφ_p n·σ/2)`, with φ_p ∈ [0, π] and n a unit vector. Moving every perturbation to the base point gives

    U_p(X) = e^{iZ₁·σ/2} e^{iZ₂·σ/2} e^{iZ₃·σ/2} e^{iZ₄·σ/2} U_p,
    Z = L_p X := (X₁, Ad(U₁)X₂, −Ad(U₁U₂U₃†)X₃, −Ad(U_p)X₄).

The second-order Taylor polynomial of f_p is

    f_p(X) = f_p(0) + ½ sin(φ_p/2) n·W + (cos(φ_p/2)/8) |W|² − (sin(φ_p/2)/4) Σ_{i<j} n·(Z_i × Z_j) + O(|X|³),

with `W = Σ Z_i`. Hence

    Hess f_p = (cos(φ_p/2)/4) L_pᵀ L_p + S_p,    S_p := −(sin(φ_p/2)/2) · L_pᵀ (½ K ⊗ [n]_×) L_p,

where K is the 4×4 antisymmetric matrix with `K_ij = −1` for i < j.

*Proof.*
1. Push the perturbation of each link through the links before it in the word. For example,
   `U₁e^{iX₂·σ/2}U₂ = e^{iAd(U₁)X₂·σ/2}U₁U₂`. Inverse links give the minus signs.
2. BCH to second order: `e^{iZ₁·σ/2}⋯e^{iZ₄·σ/2} = exp(iY·σ/2) + O(|Z|³)`, with
   `Y = W − ½Σ_{i<j} Z_i × Z_j`. This uses `[iA·σ/2, iB·σ/2] = −i(A × B)·σ/2`.
3. For `U_p = cos(φ/2) + i sin(φ/2) n·σ`, one has
   `½ Re tr(e^{iY·σ/2}U_p) = cos(|Y|/2)cos(φ/2) − sin(|Y|/2) sin(φ/2) Ŷ·n`.
4. Expanding to second order in Y gives the three terms. The bilinear form `Σ_{i<j} n·(Z_i × Z_j)` is
   `Zᵀ(½K ⊗ [n]_×)Z`.
5. The split agrees with round five's exact insertion Hessian to `1.8·10⁻¹⁵` at |a| = 0.3 and `1.3·10⁻¹⁵` at
   |a| = 0.6 (`fibre/cov_split_run.log`). ∎

**Lemma S2 (the spin norm, exact).** `‖S_p‖ = (cot(π/8)/4) sin(φ_p/2)`.

*Proof.*
1. `L_p` is an isometry from the four link variables of p onto (ℝ³)⁴: each block is ± a rotation.
2. `K ⊗ [n]_×` is a product of two antisymmetric matrices, hence symmetric. Its eigenvalues are the products of
   theirs.
3. `[n]_×` has eigenvalues 0 and ±i. K is the 4×4 sign matrix, with eigenvalues `±i cot((2j−1)π/8)`, j = 1, 2,
   that is ±2.4142i and ±0.4142i. (Check: `fibre/cov_split.py` gives `‖S_p‖/sin(φ/2) = 0.6035533905932707`
   against `cot(π/8)/4 = 0.6035533905932737`.)
4. So `‖S_p‖ = (sin(φ_p/2)/2)·(½ cot(π/8))`. ∎

**Theorem FS (proved).** Let every plaquette angle of U be at most F ≤ π. Then, as quadratic forms on the fibre
tangent space,

    P_t(U) ≥ cos(F/2) · P_cov,t(U) − (3/2) cot(π/8) sin(F/2),
    P_cov,t(U) := ¼ Σ_p L_pᵀ L_p + D_U D_U* + t C_Uᵀ C_U.

So `λ_min P_t(U) ≥ cos(F/2) Λ_cov,t(U) − 3.6213 sin(F/2)`, and the same holds for the fibre operator on ker C_U,
since `λ_min M ≥ λ_min P_t`.

*Proof.*
1. `H(U) = Σ_p Hess f_p`. By Lemma S1, `cos(φ_p/2) ≥ cos(F/2)`, and `D_UD_U*` and `tC_UᵀC_U` are positive.
2. `|Σ_p XᵀS_pX| ≤ Σ_p ‖S_p‖ |X|_p|² ≤ (cot(π/8)/4) sin(F/2) Σ_p |X|_p|²`.
3. Each link lies in 2(D − 1) = 6 plaquettes, so `Σ_p |X|_p|² = 6|X|²`. ∎

**Remarks.**
- Lemma S2 is attained on a single plaquette, so per plaquette the constant cannot be improved. What can be
  improved is the coherence between the 6 plaquettes of a link (§3).
- At F = 0 the spin term vanishes, and Theorem FS reduces to `P_t = P_cov,t`. For a flat background this is
  gauge-equivalent to the trivial one, which is Proposition FB.

## 2. Proposition SQ: why Proposition FB alone gives √F (proved)

**Proposition SQ.** There are constant backgrounds with plaquette angles ≤ F whose sup-distance to every flat
configuration is at least `c√F`. Any bound of the form `λ_min P(U) ≥ λ_min P(U₀) − Lip·d_∞(U, U₀)`, with U₀ flat
(Proposition FB), therefore gives at best `λ₀ − C√F` uniformly in such U.

*Proof.*
1. Take `a₁ = εe₁`, `a₂ = εe₂`, `a₃ = a₄ = 0`. The (1,2) plaquette is a group commutator, with angle
   `F = ε² + O(ε⁴)`.
2. Let U′ be flat (pure gauge on a simply connected region). On an R×R square in the (1,2) plane, U has holonomy
   angle about R²F, while U′ has trivial holonomy.
3. The holonomy is a product of 4R links. Changing each link by at most δ moves the holonomy angle by at most 4Rδ.
   So δ ≥ R²F/(4R) = RF/4.
4. Choose R ≈ √(π/F), so that R²F stays below π: then `δ ≥ √(πF)/4`.
5. In the other direction, Lipschitz constants of P in U are O(1), and the perturbation from U₀ is O(√F). ∎

**Why linear is still plausible.** To first order in a, a constant background is a Bloch shift θ → θ + a (exactly
so in the abelian case, Proposition FB). The minimum over θ is a critical point, so a θ-shift costs only
`O(|a|²) = O(F)`. This explains the computed `Λ_cov − λ₀ = O(F)` in §3. It is also why a proof needs
second-order perturbation theory at the band minimum, not Lipschitz bounds.

## 3. Covariant and spin parts measured (computed)

`fibre/cov_ray.py`, θ = 0, three colours, along round five's worst ray (Proposition NO's direction) and along two
random rays. Columns: `Λ_cov` (inf of the covariant part), `λ_full` (round five's operator), the effective spin
coefficient `(Λ_cov − λ_full)/F`, and Theorem FS's bound `cos(F/2)Λ_cov − 3.62 sin(F/2)`.

| ray | F | `Λ_cov` | `λ_full` | effective spin coefficient | FS bound |
|---|---|---|---|---|---|
| worst | 0.010 | 0.17683 | 0.17213 | 0.471 | 0.1587 |
| worst | 0.040 | 0.17602 | 0.15700 | 0.476 | 0.1038 |
| worst | 0.089 | 0.17479 | 0.13135 | 0.484 | 0.0129 |
| worst | 0.158 | 0.17348 | 0.09460 | 0.496 | < 0 |
| worst | 0.245 | 0.17265 | 0.04605 | 0.511 | < 0 |
| worst | 0.350 | 0.17307 | −0.01508 | 0.530 | < 0 |
| random 0 | 0.010 | 0.17720 | 0.17360 | 0.367 | 0.1594 |
| random 0 | 0.088 | 0.17798 | 0.14510 | 0.373 | 0.0192 |
| random 0 | 0.343 | 0.18374 | 0.04310 | 0.402 | < 0 |
| random 1 | 0.010 | 0.17696 | 0.17292 | 0.407 | 0.1590 |
| random 1 | 0.089 | 0.17562 | 0.13885 | 0.413 | 0.0150 |
| random 1 | 0.347 | 0.17472 | 0.01847 | 0.443 | < 0 |

Random constant backgrounds (`fibre/cov_split.py`, Bloch infimum over θ):

| |a| | F | `Λ_cov − λ₀` | slope of `λ_full` |
|---|---|---|---|
| 0.20 | 0.040 | −0.0008, −0.0005, −0.0004 | 0.375, 0.388, 0.384 |
| 0.35 | 0.120 | −0.0017, −0.0030 | 0.385, 0.504 |

**Reading.**
1. `Λ_cov` stays within 0.007 of λ₀ = 0.17712 up to F = 0.35, and on random 0 it rises. The worst-ray loss
   `λ₀ − Λ_cov` is 0.004 at F = 0.35, about 0.012F.
2. The full slope (0.37–0.55) is the spin term alone. Proposition NO's negative direction is a spin effect.
3. The effective spin coefficient is 0.37–0.53, against the rigorous `(3/4)cot(π/8) = 1.81`. The gap is the
   incoherence between the six plaquettes of a link: Lemma S2's top eigenvector is not aligned on all six at
   once. A factor of about 3.5 is available in principle.
   - Over all backgrounds the gain is not automatic, because the rotations in L_p and the axes n_p are free.
     (The Schur test on the blocks `(S_p)_{ll′}`, each of norm `sin(φ/2)/4`, gives the weaker 4.5 sin(F/2).)
   - The gain has to come from small-field backgrounds, where n_p and L_p vary slowly from plaquette to plaquette.
4. **The spin norm in constant backgrounds** (`fibre/spin_norm.py`, log `fibre/spin_norm_run.log`; worst ray;
   sup over θ of the most negative eigenvalue of `Σ_p S_p`):
   - F = 0.040: 1.950 sin(F/2) on the fibre, 1.992 sin(F/2) on all links;
   - F = 0.350: 1.871 sin(F/2) on the fibre, 1.935 sin(F/2) on all links.

   So the true spin norm in constant backgrounds is about 0.97F, half of Theorem FS's 1.81F. The spin
   eigenvalue seen by the bottom of P is half of that again (0.5F). With the constant-background norm,
   `cos(F/2)λ₀ − 1.95 sin(F/2)` stays positive up to F = 0.181.

## 4. Conjecture CV and the threshold (conjecture)

**Conjecture CV.** For every background with plaquette angles ≤ F ≤ 0.35, `Λ_cov,t(U) ≥ λ₀ − 0.03F` (t ≥ 256).

**Consequence (from Theorem FS).**
- `λ_min ≥ cos(F/2)(λ₀ − 0.03F) − 3.6213 sin(F/2) ≈ λ₀ − 1.84F`, positive for F < 0.0962. With
  `Λ_cov ≥ λ₀`: F < 0.0977.
- The computed threshold is F_c ≈ 0.32, so Theorem FS loses a factor of 3.3 in F. That factor splits into the
  coherence between plaquettes (1.81F against the true 0.97F, §3 item 4) and the misalignment between the spin
  top mode and the bottom of P (0.97F against 0.5F).

**What (S) needs.** (S) asks for fibre convexity when all fine plaquette angles are at most ε_G:
- with Theorem FS and CV, ε_G < 0.096;
- the typical angle at coupling β is `φ_rms ≈ √(6/β)`, from `⟨1 − ½tr U_p⟩ ≈ 3/(4β)`;
- so convexity holds at typical plaquettes only for β ≳ 650 with the proved constant, or ≳ 60 with F_c.

At the scales of the window (β ≤ 12) almost every plaquette is "large", and (S) is a statement about the deep
ultraviolet end of (A), reached after many blocking steps. It does not replace (W) in the window.

**Bakry–Émery form (idea).** On the orbit space of the fibre, the quotient Hessian of βS is at least
`β(λ₀ − cF)` on the small-field region. The Ricci curvature of SU(2) (½ per free link, ¼ per pair in the induced
metric) helps only in the gauge directions, which are already quotiented out. So the log-Sobolev constant of the
small-field fibre is at least `β(λ₀ − 1.84F)`, given CV. This is the form in which (S) enters Theorem X.

## 03. The two-step (b = 4) effective action at β = 2.5, against the interface budget

Yang–Mills bridge, round six, 21 December 2026. SU(2), D = 4. Code and logs are in `effective/`:
- `eff_b4.py` → `fleet_eff_b4.log`, analysed by `eff_analyze.py` into `eff_b4_summary.json`;
- `eff_loops.py` → `fleet_eff_loops.log`;
- `dob_count.py` → `dob_count.json`;
- `sap_count.py` → `sap_count.json`;
- `eff_dob.py` → `eff_dob.json`;
- `run_scan.sh` (β = 2.0, 2.25) → `fleet_eff_scan.log`, analysed by `eff_scan.py` into `eff_scan.json`.

Summary.
- **computed** (§1). The b = 4 coarse field `V = U U U U` at fine β = 2.5 (16⁴ lattice, about 23,000 configurations
  in each of two independent Fleet runs) has these first-order couplings:

  | term | value |
  |---|---|
  | plaquette, by plaquette matching | `β_eff = 0.0964 ± 0.0004` |
  | plaquette, by Schwinger–Dyson | `b_p = 0.0946 ± 0.0004` |
  | 1×2 rectangle | `0.0054 ± 0.0003` (loops), `0.0053 ± 0.0003` (Schwinger–Dyson) |
  | chair | `0.0099 ± 0.0003` |
  | twisted hexagon | `0.0106 ± 0.0003` |
  | adjoint plaquette | `c₁ = −0.0009 ± 0.0002` |
  | plaquette pairs | consistent with 0 (tube), −0.0005 (coplanar) |

  The coarse six-link loops are 3.4 (rectangle), 5.3 (chair) and 97 (hexagon) times their Wilson values at
  β_eff. This is the perimeter law of the fine theory seen from the coarse lattice.
- **fixed** (§2). Round five's (I) at K\* = 2, "the two-step action within ‖Ψ‖_r < 0.0244 of Wilson at 0.095", is
  false. The rectangle alone gives `‖Ψ‖_r = 0.78` (33 times the budget). The adjoint term alone is 3.4 times the
  budget.
- **proved** (§3, reduction). The interface can be stated without a perturbative budget: (I′), the tilted
  single-link Dobrushin sum of the coarse conditional laws is below 1 (Theorem D′ with single-site boxes). This
  charges each loop term its exact TV influence `C(β_X) = 0.4244β_X`, about 80 times less than (X\*_w) for the rectangle (31 against 2615 per unit coupling).
- **computed** (§3). At K\* = 2 from β = 2.5, through six-link loops at first order:

      α₁ = 0.562 (plaquette) + 0.174 (rectangle) + 1.109 (chair) + 0.395 (hexagon) + 0.013 (adjoint) + 0.09 (pairs)
         = 2.34 ± 0.05.

  So (I′) fails at K\* = 2, and the chairs are the largest term.
- **computed** (§5, β scan). The same first-order sum through six-link loops is `0.15 ± 0.09` at β = 2.0 (every
  coarse loop is at noise level, `u < 2·10⁻⁴`), `0.19 ± 0.04` at β = 2.25, and `2.35 ± 0.05` at β = 2.5. The coarse
  plaquette `u = W(4×4)` jumps from 0.0027 to 0.024 between 2.25 and 2.5, and the six-link shell from 0.06 to 1.68.
- **conjecture** (§4). Over loop length, the shell ratio (six-link shell over four-link shell) is 2.9 at β = 2.5, so
  the loop sum diverges there at b = 4. At b = 8 the couplings fall ×0.002 per two links, against a polygon entropy
  of ×25 (6, 114, 2868 polygons of length 4, 6, 8 through an edge). So the interface is at **K\* = 3 (b = 8) from
  β = 2.5**, and K\* = 2 is safe only for β ≲ 2.0–2.25. This replaces round five's "two steps suffice for β ≤ 2.68
  by plaquette matching". Plaquette matching sees only the plaquette term.

---

## 1. The coarse couplings (computed)

**Runs.**
- Fine 4D SU(2) Wilson at β = 2.5 on 16⁴, heat bath, 150 thermalisation sweeps, a measurement every 2 sweeps.
- Coarse field: `V_μ(X) = U_μ(4X)U_μ(4X+e)U_μ(4X+2e)U_μ(4X+3e)` on the 4⁴ coarse torus, two b = 2 decimations.
- Run A (`eff_b4.py`): 16 streams, 22,778 configurations. Run B (`eff_loops.py`): 16 streams, 23,520
  configurations.
- Errors: jackknife over the 16 independent streams.
- Checks: every loop is gauge invariant to 3·10⁻¹⁸ under a random coarse gauge transformation, and equals 1 on the
  cold configuration. The rectangle staple satisfies `Σ⟨V, conj(staple)⟩ = 6Σ(rectangles)` to 4·10⁻¹⁴.

**First-order relations.**
- Write the coarse action as `Σ_C (β_C/2) χ_½(W_C) + Σ_p c₁ χ₁(W_p) + Σ c_{pp′} χ_½(W_p)χ_½(W_p′)`.
- To first order in the couplings, a term `(β_C/2)χ_½(W_C)` raises `⟨½ tr W_C⟩` by `β_C/4`. Hence
  `β_C = 4(⟨½tr W_C⟩ − Wilson value)`.
- The Wilson values at β_eff are u², u², 2u³ for the rectangle, chair and hexagon. The hexagon has two minimal
  surfaces of three plaquettes.
- `⟨χ₁(W_p)⟩ = c₁ + 3I₃(β_eff)/I₁(β_eff)`. The Wilson part is exact for one plaquette.
- Schwinger–Dyson: at strong coupling, `E[V | rest] = ¼(b_p A_p + b_R A_R) + O(b²)`, with A the conjugate staple
  sums. The normal equations give b.

**Results.**

| quantity | value | Wilson at β_eff | ratio |
|---|---|---|---|
| `u = ⟨½tr W_p⟩` (fine 4×4 loop) | 0.02410 ± 0.00011 (A), 0.02399 ± 0.00009 (B) | — | — |
| β_eff from `u = I₂/I₁` | 0.0964 ± 0.0004 | — | — |
| `b_p` (Schwinger–Dyson) | 0.0946 ± 0.0004 | — | — |
| rectangle (fine 4×8) | 0.00193 ± 0.00006 (A), 0.00196 ± 0.00007 (B) | u² = 0.00058 | 3.41 ± 0.13 |
| chair | 0.00305 ± 0.00007 | u² | 5.30 ± 0.14 |
| twisted hexagon | 0.00267 ± 0.00006 | 2u³ = 2.8·10⁻⁵ | 97 ± 2 |
| `χ₁/3` of the plaquette | (7 ± 6)·10⁻⁵ | 3.9·10⁻⁴ | — |
| plaquette pairs, coplanar / tube | 0.00080 / 0.00058 | u² + (rect − u²)/4 / u² | — |

| coupling | value |
|---|---|
| β_R from loops / from Schwinger–Dyson | 0.0055 ± 0.0003 (B), 0.0054 ± 0.0003 (A) / 0.0053 ± 0.0003 (A) |
| β_chair | 0.0099 ± 0.0003 |
| β_hexagon | 0.0106 ± 0.0003 |
| c₁ (adjoint) | −0.0009 ± 0.0002 |
| c (coplanar pair), c (tube) | −0.0005 ± 0.0001, 0.0000 ± 0.0001 |

The two rectangle estimators use different observables (a loop expectation, and a regression of V on staples)
and agree.

**Why.** The ratio of the rectangle to the Wilson value is `W(4×8)/W(4×4)²`. For `W = A e^{−σ·Area − μ·Perimeter}`
it equals `e^{8μ}/A`. Fitting gives an effective μ ≈ 0.24 per fine link. The coarse loops of length 6 all have
`⟨W⟩ ≈ 0.002–0.003`, set by the 24-link fine perimeter and almost blind to the coarse area. A Wilson action at
β_eff cannot produce this; six-link terms of size ~0.01 can.

## 2. Against round five's budget (fixed)

(X\*_w) at r = 1.2 asks for `(14r + 1)‖Ψ‖_r < 1 − (12 + r + 1/r)C(β_eff)`, that is `‖Ψ‖_r < 0.0239` at
β_eff = 0.0964 (0.0245 at b_p).

The weights `Σ_{X∋y} |X| r^{diam_τ X}` per unit coupling, at the worst link (a time link), are:
- rectangles: `6(6r + 12r²) = 146.9`, with `‖Ψ_X‖ = |β_R|`;
- adjoint plaquettes: `72r = 86.4`, with `‖Ψ_X‖ = 3|c₁|`.

| term | `‖Ψ‖_r` contribution | ratio to the budget |
|---|---|---|
| rectangle (loops) | 0.79 | 33 |
| rectangle (Schwinger–Dyson) | 0.78 | 32 |
| adjoint | 0.082 | 3.4 |

So round five's statement that (I) at K\* = 2 would hold "if the two-step action is within 0.0244 of Wilson at 0.095"
is answered: it is not. In that form, (I) fails at K\* = 2 from β = 2.5.

## 3. The direct interface (I′)

**Reduction (proved).** Theorem D′ with single-site boxes (round two, file 05; SC.1) applies to any quasilocal
specification. If, in temporal gauge, the coarse conditional laws satisfy

    α_r := sup_x Σ_y r^{t_y − t_x} q_{xy} < 1   for some r > 1,
    q_{xy} := sup TV( law(V_x | rest), law(V_x | rest with V_y changed) ),

then `ρ(𝔉_{≤0}, 𝔉_{≥n}) ≤ C_D r^{−n}` for the coarse measure. In Theorem X this replaces (I) together with
(X\*_w). It needs no effective action, only the coarse conditional laws.

**Influence per term (first order).**
- A fundamental loop term `(β_X/2)χ_½(W_X) = β_X⟨v, s⟩` contributes `q ≤ C(β_X) = L₁(β_X)/I₁(β_X)`. Changing y
  rotates one unit staple of strength β_X, and by Theorem L\* the TV is at most C(β_X), whatever the other staples
  are. For small β, `C(β) = 0.42441β = 4β/(3π)`.
- A pair term `c χ_½(W_p)χ_½(W_p′)` contributes `(16/3π)|c|`.
- An adjoint term contributes `|c₁|`.

**Incidence counts** (`dob_count.py`, temporal gauge; y runs over the other spatial links of a term through x,
grouped by time offset):

| term | per link | dt = 0 | dt = ±1 | dt = ±2 |
|---|---|---|---|---|
| plaquette | 6 | 12 | 1, 1 | — |
| rectangle | 18 | 64 | 4, 4 | 1, 1 |
| chair | 72 | 184 | 40, 40 | — |
| twisted hexagon | 24 | 56 | 16, 16 | — |
| coplanar pair | 21 | 88 | 6, 6 | 1, 1 |
| tube pair | 24 | 88 | 24, 24 | — |

The plaquette row reproduces Theorem L\*'s `12 + r + 1/r`. The enumeration finds 3 of the 4 hexagons per cube; the
table is scaled by 4/3, and the measurement averages three symmetric copies.

**The sum at K\* = 2 from β = 2.5** (`eff_dob.py`, `eff_dob.json`):

| term | r = 1 | r = 1.2 |
|---|---|---|
| plaquette, `14C(b_p)` | 0.562 | 0.563 |
| rectangle | 0.174 ± 0.009 | 0.175 |
| chair | **1.109 ± 0.031** | 1.115 |
| twisted hexagon | 0.395 ± 0.010 | 0.397 |
| adjoint | 0.013 | 0.013 |
| pairs | 0.09 ± 0.03 | 0.09 |
| **total** | **2.34 ± 0.05** | **2.35 ± 0.05** |

The direct form is about 80 times more economical than (X\*_w): the rectangle costs 0.17 here and 17.8 × 0.78 = 14
there. It still fails at b = 4, because there are 72 chairs and 24 hexagons per link, each with a coupling twice
the rectangle's.

## 4. Loop length and the right K\* (conjecture)

**Polygon count** (`sap_count.py`, exact): there are 6, 114 and 2868 self-avoiding polygons of length 4, 6 and 8
through an edge of ℤ⁴. That is ×19 and then ×25 per two links, tending to `μ₄² ≈ 46`.

**Coupling decay.**
- At b = 4 from β = 2.5, the first-order couplings fall from 0.095 (length 4) to about 0.01 (length 6): ×0.1 per
  two links.
- If this persists, the length-8 shell contributes about `2868 × 5.3 × C(4 × 2.4·10⁻⁴) ≈ 6` to α₁. The sum over
  lengths grows by about ×2.5 per shell, so it diverges.

**At b = 8.** Per two coarse links the perimeter costs `e^{−16μ} ≈ 0.02` and the area at least `e^{−64σ} ≈ 0.1`,
with σ ≈ 0.034 and μ ≈ 0.24 at β = 2.5. So the couplings fall ×0.002 per two links, against an entropy of ×25.
The plaquette coupling is ~4·10⁻⁴, and the sum is about `14 × 0.42 × 4·10⁻⁴ ≈ 0.002`.

**Conjecture (K\*).** From β = 2.5, (I′) fails at K\* = 2 and holds at K\* = 3 with a wide margin. The cost is
that (W) is then needed at three scales, the third for the b = 4 action of §1. That action is not near Wilson at
0.095, and its own single-link Dobrushin sum is 2.3.

## 5. β scan: where K\* = 2 still works (computed)

**Run** (`eff_loops.py`, `run_scan.sh` → `fleet_eff_scan.log`; analysis `eff_scan.py` → `eff_scan.json`). The same
16⁴ lattice and b = 4 coarse field, at β = 2.0 and 2.25, with 8 streams and about 9,000 configurations each. The
first-order rules are as in §3, except that the plaquette coupling is the plaquette-matched β_eff.

| β | `u = W(4×4)` | β_eff | β_rect | β_chair | β_hexagon | six-link shell | total α₁ (r = 1) |
|---|---|---|---|---|---|---|---|
| 2.00 | (−0.7 ± 1.1)·10⁻⁴ | ≈ 0 | (−1 ± 3)·10⁻⁴ | (2 ± 4)·10⁻⁴ | (3 ± 4)·10⁻⁴ | 0.04 ± 0.05 | 0.15 ± 0.09 |
| 2.25 | 0.00274 ± 0.00007 | 0.0110 | (8 ± 3)·10⁻⁴ | (−3 ± 4)·10⁻⁴ | (1 ± 5)·10⁻⁴ | 0.06 ± 0.04 | 0.19 ± 0.04 |
| 2.50 | 0.0240 ± 0.0001 | 0.0960 | 0.0055 ± 0.0003 | 0.0099 ± 0.0003 | 0.0106 ± 0.0003 | 1.68 ± 0.04 | 2.35 ± 0.05 |

At β ≤ 2.25 the totals are dominated by the absolute values of noise (pairs, chairs). They are upper estimates.

**Reading.**
- The six-link shell over the four-link (plaquette) shell is 2.9 at β = 2.5 and about 0.9 ± 0.6 at β = 2.25. At
  β = 2.0 every coarse loop is below 2·10⁻⁴.
- So at b = 4 the first-order interface holds at β = 2.0 with a wide margin. It holds through six links at 2.25,
  with the length-8 shell undecided. It fails at 2.5.
- The change is fast: between β = 2.25 and 2.5, W(4×4) grows ninefold and the six-link couplings more than tenfold.
- Answer to item 3: against round five's 0.0244 budget, the two-step action at β = 2.5 fails by a factor of 33.
  In the direct form (I′), which is the right one, it fails by a factor of 2.3 through six links and diverges in
  loop length. The interface from β = 2.5 is at b = 8. From β ≤ 2.0 it is at b = 4.

## 04. One-loop block shift at b = 6: finished, and it does not follow the 1/b law

Yang–Mills bridge, round six, 21 December 2026. SU(2), D = 4, decimation with block factor 6, one loop around a
slowly varying abelian background. This is round five's file 04, continued. Code: `oneloop/oneloop_b.py`
(unchanged since round four), `oneloop/oneloop_resume.py`, `oneloop/oneloop_b6_finish.py`. Data:
`oneloop/tasks_b6.jsonl` (all 72 sectors) and `oneloop/aggregate.log`. Fleet logs: `oneloop/fleet_b6_run1.log`
(30 sectors) and `oneloop/fleet_b6_run4.log` (the last 9). Runs 2 and 3 failed on a refused remote session before
starting, and their logs are kept.

Summary.
- **computed.** All 72 Bloch sectors of b = 6 are done: L₁ = 36, transverse L = 24 (L/b = 4), m = 1, 2, field tags
  0 and 1 (C_A level). The 39 missing sectors took 5 to 18 minutes each on Fleet, 12 and then 9 at a time.
- **computed.** `δ^{(6)}(k)` at `kb = π/3` and `2π/3`:

  | m | kb | s | `δ^{(6)}(k)` |
  |---|---|---|---|
  | 1 | π/3 | 0.03038 | 1.85675 |
  | 2 | 2π/3 | 0.12061 | 1.71489 |

  The neutral part is `0.2498084` against the exact `(1 − 6⁻⁴)/4 = 0.2498071`. This is Theorem N at b = 6.
- **computed.** `δ^{(6)}(0) = 1.905`. Three extrapolations agree: linear in s gives 1.9045, linear in (kb)² gives
  1.9040, and b = 3's curvature gives 1.9074. The C_A-only bias, measured at b = 3, is −0.0003. The L/b = 4
  finite-size shift, measured at b = 3, is +0.004. So the best value is **1.91 ± 0.01**.
- **fixed.** Round five predicted `δ^{(6)} = 1.836` from the law `κ(b) = κ∞ − c/b` (fitted on b = 2, 4, confirmed at
  b = 3) and called the 1/b law settled. At b = 6 the value is 0.07 higher, so the 1/b law with `κ∞ = 1.31` is not
  confirmed. The data `κ(b) = 0.879, 1.026, 1.098, 1.239` at b = 2, 3, 4, 6 are not fitted well by any two-parameter
  1/b law. The k-slope per unit (kb)² is proportional to b across b = 3, 4, 6 (−0.0074 ± 0.0004 per unit b), so the
  b = 6 extrapolation is consistent with the others (§2).
- **conjecture.** For (A) this is the favourable direction. Every measured shift is larger than the universal
  `8b₀ ln b`, so every b = 2 step contracts. The sum of the non-universal excess, κ∞, is not yet determined (≥ 1.24).

---

## 1. Runs (computed)

Each sector gives the one-loop response of the decimated action to an abelian background of momentum
`k = 2πm/L₁` along the long axis and field tag t, where t = 1 is field strength ε and t = 0 is the reference.
`δ = −16·C/s`, summed over four parts.

| part | m = 1 | m = 2 |
|---|---|---|
| gluon, neutral | 0.249808 | 0.249808 |
| gluon, charged | 1.439474 | 1.365669 |
| ghost, neutral | 0 | 0 |
| ghost, charged | 0.167470 | 0.099409 |
| **total** | **1.856752** | **1.714887** |

At b = 3 and L/b = 4 the ghost–gluon split also moved strongly with k and L, while the total settled.

## 2. Extrapolation to k = 0 (computed)

| form | `δ^{(6)}(0)` |
|---|---|
| linear in `s = 4 sin²(k/2)`, two points | 1.90452 |
| linear in `(kb)²` | 1.90404 |
| quadratic in `(kb)²` with b = 3's relative curvature (`c/a = −0.0150` per (kb)², from L = 12, m = 1, 2, 3) | 1.90743 |

Corrections, both measured at b = 3:
- Richardson (C_A only): −0.0003.
- L/b = 4 against L/b = 8: +0.004 (1.4304 → 1.4340).

**`δ^{(6)}(0) = 1.91 ± 0.01`.**

**The slope.** b = 6 reaches no smaller kb than π/3: kb = π, at m = 3, is excluded. So the slope is fixed by two
points, both at kb ≥ 1.05. It can be checked against the other block factors, all at the two smallest momenta:

| b | L/b | slope of δ per unit (kb)² | slope / b |
|---|---|---|---|
| 3 | 8 | −0.0233 | −0.0078 |
| 4 | 8 | −0.0295 (round four, run B) | −0.0074 |
| 6 | 4 | −0.0431 | −0.0072 |

The slope per (kb)² grows like b, with the same constant to 8% across b = 3, 4, 6. So the b = 6 extrapolation
follows the same pattern as the others, and the excess over the 1/b law is not an artefact of the two-point slope.
At b = 4 the L/b = 4 run (round four, L = 16) gave 1.6105–1.6109 against 1.612–1.614 at L/b = 8. This agrees with
b = 3's sign and size of the finite-size shift.

## 3. What it does to C14 (fixed, and a new form)

`8b₀ = 0.371511` and `8b₀ ln 6 = 0.665658`.

| b | `δ^{(b)}(0)` | `κ(b) = δ − 8b₀ ln b` |
|---|---|---|
| 2 | 1.137 | 0.879 |
| 3 | 1.434 | 1.026 |
| 4 | 1.613 | 1.098 |
| 6 | 1.905 (1.91 ± 0.01) | 1.239 |

| law | fitted on | `κ(6)` predicted | measured |
|---|---|---|---|
| `κ∞ − c/b` (round five) | b = 2, 4 | 1.171 (δ = 1.836) | 1.239 |
| `A − B/b` | b = 3, 4, 6 | — | residuals ±0.02; misses b = 2 by 0.08 |
| `A − B/b − C/b²` | all four | 1.234 | residuals ≤ 0.015, with C = −1.55 (no longer a small correction) |
| `A + B ln b` | all four | 1.238 | residuals ≤ 0.012, with B = 0.32 |

The last row would mean a non-universal ln b term, which cannot persist as b → ∞: the coefficient of ln b in a
one-loop shift is universal. The k-slopes (§2) do not point to a systematic at b = 6. The likelier reading is that
the approach to κ∞ is slower than 1/b at these b, or not monotone in the correction terms: b = 3 is the only odd
block factor, and it was the one that "confirmed" the 1/b law. On the even values alone (b = 2, 4, 6), the
three-parameter fit `A − B/b − C/b²` gives A = 1.62 with a large C. That is not a stable estimate.

The 1/b law is withdrawn as "settled" (round five, file 04 §2–3). It stands as a conjecture, with `κ∞ ≥ 1.24`.
The next value that would decide it is b = 8. That is out of reach of sparse LU in a light job (round five's
fixed item 7).

**Theorem C composition.** `δ^{(6)} − δ^{(3)} = 0.47 ± 0.01` is the one-loop shift of a b = 2 step taken after a
b = 3 block. The 1/b law said 0.403. Either way it is above the universal 0.2575.

## 4. For (A)

AF′ needs every step to contract and the flow to reach the window. Both hold with room to spare in every
measurement: the step shifts exceed `8b₀ ln 2 = 0.2575` by 0.88 (first step), 0.22 (second) and
0.21 (2 after 3). A larger κ∞ only shortens the flow to strong coupling.

The open numbers:
- **b = 5**, the second odd block factor. It tests whether b = 3 was the outlier that made the 1/b law look
  settled. Its sectors sit between b = 4 (seconds) and b = 6 (5–18 minutes), so it fits in light jobs.
- **b = 6 at L/b = 6**, to replace the borrowed finite-size shift. It needs about 3.4 times the memory per sector,
  which is beyond a light job.
