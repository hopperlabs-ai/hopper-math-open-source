# Zeros, fluid models and arithmetic

[All papers](README.md) · [Correction history](../../../CORRECTIONS.md)

## M038

**Joint bounds on multiplicity tails and repeated zeros off the line**

**Open question** · M038 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](m038/paper.pdf) · [Editable manuscript](m038/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The central question remains open. Read the argument as a partial result or a test of the proposed approach. This paper makes no claim to resolve a Millennium Prize Problem.

### Scope

The bounds depend on the analytic assumptions and the admitted family of tests. Changing the admissible family changes the optimization. The paper is a methods supplement and makes no numerical-record claim.

### Which multiplicity bounds survive a change of analytic inputs?

### Abstract

A zero counted with multiplicity belongs to several nested tail sets. Treating those sets as independent can create impossible combinations. We derive the accounting identity and separate it from the analytic assumptions needed to obtain a numerical bound.

### Nested tail counts

Take a finite list of distinct zeros with positive integer multiplicities m. Write T(j) for the number of entries with m at least j. Summing T(j) over positive j counts each entry m times. Thus the number of repeated occurrences beyond the first is the sum of T(j) for j at least two. The number of distinct zeros that repeat is only T(2).

### Why the normalization changes the question

For multiplicities 4,2,1 the tails are 3,2,1,1. There are four occurrences beyond the first, two distinct repeated zeros and six occurrences belonging to repeated zeros. Dividing these counts by seven or by three gives different statistics. A comparison with an external analytic estimate has to match both numerator and denominator.

If the list is split into two disjoint locations, the tail identity holds at each location. Any sharper allocation rule requires its own hypotheses on admissible costs. An optimized result over one set of allowed inputs need not persist when an extra constraint is imposed.

### Scope of the argument

This remains a methods paper. The finite identities assign no numerical priority and do not validate the external zero estimates.

### Questions for the next draft

#### M038-1 · Input ledger

Map each inequality in §§5.4–5.6 to the source theorem, normalization, interval and hypotheses. Record which steps are conditional on a zero-location assumption.

#### M038-2 · Family 384

Identify the exact record denoted by 384 in the review notes. List the inequalities allowing it and repeat the projection with and without that input.

#### M038-3 · Independent reproduction

Give the feasible optimizer and a dual or elimination certificate for each claimed bound. Separate rounding error from the analytical remainder.



### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## M039

**Quantitative separation of affine profiles on shrinking Navier–Stokes cylinders**

**Companion study** · M039 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](m039/paper.pdf) · [Editable manuscript](m039/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

This study supplies a calculation, comparison or supporting argument for related work. This paper makes no claim to resolve a Millennium Prize Problem.

### Scope

A lower bound on the separation from an affine profile can exclude that profile under the flow and window hypotheses. It does not exclude other local shapes or give a universal continuation estimate.

### Review question

Use as a quantitative exclusion test. Compare the vorticity and strain balance with existing local weak estimates. State the force and frame assumptions at each application.

#### Worked check

Give a finite diagnostic with error bars or exact bounds. Identify what remains inaccessible to this diagnostic.

#### Effect on the claim

Give the exact replacement sentence for M039, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X09

**Jensen tests and positivity diagnostics**

**Open question** · X09 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x09/paper.pdf) · [Editable manuscript](x09/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The central question remains open. Read the argument as a partial result or a test of the proposed approach. This paper makes no claim to resolve a Millennium Prize Problem.

### Scope

Direct ball arithmetic establishes alternating signs on 336 dyadic lists for degrees 1 through 16 and shifts 0 through 20. The second evaluator rejected all 336 changed lists. No inference to every degree or shift is made.

### What remains after 336 finite Jensen tests?

### Abstract

The dyadic sign certificates cover degrees one through sixteen and shifts zero through twenty. We give the logic of the certificate and separate the further Li-coefficient and quadratic-form questions from that finite result.

### The sign certificate

Let P be a real polynomial of degree d. If d+1 strictly increasing test points give alternating, nonzero signs, continuity puts a distinct root in each intervening interval. Degree forces every root to be simple and real. If the last point is zero, every root lies strictly to its left. The test needs signs at the points and does not require estimating individual roots.

### A boundary that rejects a false inference

The polynomial (1+x)² has a double real root. Adding any positive constant removes both real zeros. Therefore a small coefficient error cannot by itself preserve reality of roots. At a proposed test point q the bound on the evaluation error is the sum of the coefficient error bounds weighted by the corresponding powers of |q|. A sign transfers only when its margin exceeds this bound.

The X09 calculation evaluates the analytic coefficient balls directly. The separate verifier accepts 336 lists and rejects the 336 endpoint mutations. Both paths use FLINT. No finite collection of these signs proves an assertion over all degrees and shifts.

### Scope of the argument

The 336 sign certificates remain a finite result. The Li and H08 experiments require their own evidence, and the Riemann hypothesis remains outside this conclusion.

### Questions for the next draft

#### X09-1 · Independent implementation

Supply a coefficient enclosure using an independent implementation or derivation. Compare the smallest certified sign margins with the current point lists.

#### X09-2 · Li coefficients

Write the exact formula and enclose each truncation remainder and roundoff contribution for the forty reported indices. Retain undecided signs explicitly.

#### X09-3 · H08 domain

Intersect the tested quadratic-form domain with M038. Report the normalization, spectral error bound and the smallest certified margin on that intersection.



### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X10

**Vorticity depletion and shell-model comparisons**

**Open question** · X10 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x10/paper.pdf) · [Editable manuscript](x10/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The central question remains open. Read the argument as a partial result or a test of the proposed approach. This paper makes no claim to resolve a Millennium Prize Problem.

### Scope

Triangular spikes can vanish at every prescribed grid point and still have infinite total area. An integrable envelope or summable interpolation error is needed to convert sampled peaks into a continuation estimate.

### From vorticity samples to an integral in time

### Abstract

A time grid can miss the part of a vorticity curve that matters most for continuation. We give an explicit example and derive a sufficient interpolation budget. The proposed application still requires a spatial error estimate and the appropriate equation-specific hypotheses.

### What a sample can miss

Take times t(j) = 1 − 2 to the power −j, starting at zero. On each interval of length h place a triangular spike of height 2/h with zero endpoint values. The resulting function is continuous on [0,1). Every sample vanishes and each interval contributes one unit of area. Its integral diverges. This is an example of a scalar function, with no assertion about realizability by fluid flow.

### A sufficient quantitative replacement

On interval j suppose the computed value at the left endpoint is M, the error in the spatial supremum is at most E and a temporal Lipschitz constant for the exact norm is L. The exact norm at elapsed time s is at most M + E + Ls. Integration bounds the contribution by (M + E)h + Lh²/2.

Summability of these bounds controls the time integral. An estimate on resolved modes leaves an additional spatial tail. The classical Beale–Kato–Majda criterion concerns Euler in its specified setting. A viscous calculation requires its own continuation statement.

### Scope of the argument

The scalar bound is conditional on the interpolation data. Neither shell thresholds nor a resolved peak establish global regularity.

### Questions for the next draft

#### X10-1 · Equation and norm

Supply the exact continuation theorem used, solution class, domain and boundary conditions. Distinguish Euler, viscous flow and the shell-model comparison.

#### X10-2 · Resolution

For each retained grid give initial data, viscosity, time steps, de-aliasing rule and a bound on the omitted modes. Identify how L and E are obtained.

#### X10-3 · Tail sum

Evaluate the proposed budget on nested intervals with a proved remainder. If only a finite diagnostic is possible, state the last resolved time and uncertainty.



### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X11

**Selmer counts and Cassels–Tate square orders**

**Open question** · X11 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x11/paper.pdf) · [Editable manuscript](x11/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The central question remains open. Read the argument as a partial result or a test of the proposed approach. This paper makes no claim to resolve a Millennium Prize Problem.

### Scope

Subtracting the rank and rational torsion contribution from the Selmer dimension gives the dimension killed by two. A perfect alternating pairing gives a square order under its own hypotheses. Neither calculation determines the full analytic order.

### What a 2-Selmer count determines about the reported orders

### Abstract

A descent gives a dimension once rank and rational torsion are specified. We separate this count from the order predicted by an analytic formula and identify the missing arithmetic checks in the reported example.

### Dimension accounting

For an elliptic curve over the rationals, let s be the dimension of its 2-Selmer group, t the dimension of rational 2-torsion and r the rank. The descent exact sequence gives dimension s − t − r for the subgroup of the Tate–Shafarevich group killed by two. Indeed the free part contributes r to the rational points modulo doubling, and the finite part contributes t by comparing the kernel and cokernel of doubling.

### Rank sensitivity

For the curve y² = x³ − n²x with nonzero n the three rational roots give t = 2. The reported pure Selmer dimension 12 has already removed t. Under rank zero the predicted size killed by two is 2 to the power 12, or 4,096. Under rank two it is 1,024. The two alternatives illustrate the dependence on rank.

The count of elements killed by two cannot by itself fix the order of the entire group. For example a pair of cyclic groups of order two and a pair of cyclic groups of order four both have four elements killed by two, while their orders are four and sixteen.

### Scope of the argument

The rank alternatives are arithmetic implications. The reported curve-specific rank and analytic order need independent confirmation.

### Questions for the next draft

#### X11-1 · Rank input

For n = 256056295825417, give the independent rank argument, squarefree reduction and count convention. State exactly what the reported nonvanishing result implies.

#### X11-2 · Descent data

Insert the original Selmer matrix, dimension calculation and rational torsion adjustment. Show that the pure dimension has removed the torsion term once.

#### X11-3 · Analytic comparison

State the period, regulator, local factors and hypotheses behind the analytic order. Audit the pairing argument and distinguish full order from the subgroup killed by two.



### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.
