# Runners, matrices and matchings

[All papers](README.md) · [Correction history](../../../CORRECTIONS.md)

## D06

**Six consecutive runners with variable starting phases**

**Working paper** · D06 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](d06/paper.pdf) · [Editable manuscript](d06/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The scope below applies to this manuscript. Earlier or independent work may exist.

### Scope

A common phase shift can be free in a quotient and costly at fixed clock time. A minimizing path in the quotient therefore needs a compatible lift before it gives the same fixed-time radius.

### Review question

Prioritize the profile and topological obstruction. State the quotient and fixed-clock metrics separately and check every reflected path segment.

#### Worked check

Verify the assumptions on a boundary case. Supply an independent enumeration or hand calculation.

#### Effect on the claim

Give the exact replacement sentence for D06, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## D07

**Pair formulas and phase stability for consecutive runners**

**Companion study** · D07 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](d07/paper.pdf) · [Editable manuscript](d07/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

This study supplies a calculation, comparison or supporting argument for related work.

### Scope

At a zero-length edge two consecutive endpoints coincide. The path may be shortened without introducing a new segment, but endpoint counts can then duplicate a case. The endpoint 2(q+h) = 3m needs this convention.

### Review question

Pair with D06 while keeping the two distinct radii clear. Ask for a fresh check of zero-length edges and the even endpoint q+h=3m/2.

#### Worked check

Verify the assumptions on a boundary case. Supply an independent enumeration or hand calculation.

#### Effect on the claim

Give the exact replacement sentence for D07, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## D08

**Completion of short partial Hadamard matrices**

**Open question** · D08 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](d08/paper.pdf) · [Editable manuscript](d08/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The central question remains open. Read the argument as a partial result or a test of the proposed approach.

### Scope

The constructive criterion can be read for a given partial matrix. A typical-case probability must also count admissible lattice periods and control the conditional denominator. The probabilistic headline remains conditional.

### Why a random column histogram needs the right weights

### Abstract

A deterministic completion test for orthogonal sign rows can be studied on histograms. The probability of passing that test depends on how the columns are labelled. We give the exact finite conversion and identify what a uniform estimate still has to control.

### Normalize the columns

Multiply each column by its first sign. The first row becomes all positive. The other rows give a binary word per column. This transformation preserves row inner products. Each normalized labelled matrix has exactly two choices of original sign per column. That common factor cancels when conditioning on orthogonality.

### Two admissible histograms

Given counts h of the words and total length N, the number of labelled arrangements is N! divided by the product of h! over all cells. With four rows and length eight, use all eight three-bit words once, or the four even-parity words twice each. In both cases each bit is balanced and every two-bit marginal is uniform, so the normalized rows are orthogonal.

The first histogram has 40,320 arrangements and the second has 2,520. The ratio is sixteen. Uniform sampling over feasible histograms would weight them equally. A conditional probability bound must therefore sum the correct masses before dividing by the mass of the orthogonality constraints.

### Scope of the argument

The finite weighting identity is unconditional. The exponential failure estimate remains a separate claim until the lattice and tail estimates are justified together.

### Questions for the next draft

#### D08-1 · Support lattice

Identify the attainable residue classes of the conditioned histogram. Record the lattice covolume and explain any exceptional values of k and N.

#### D08-2 · Uniform tail

Give the error bound as k grows with N. Specify constants, the admissible range of M = N divided by 2 to the power k−1, and where uniformity enters.

#### D08-3 · Transfer to completion

Bound the conditioning denominator and insert the switch-packing criterion. Check the resulting failure event against labelled examples, including the two histograms above.



### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## D09

**Row deletion does not certify Hadamard completion**

**Companion study** · D09 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](d09/paper.pdf) · [Editable manuscript](d09/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

This study supplies a calculation, comparison or supporting argument for related work.

### Scope

For each deleted row there may be a different completion. This is logically weaker than one completion compatible with all rows. The order-sixteen witness uses that difference in the order of the quantifiers.

### Review question

Release the order-16 witness with all deletion completions. Verify the infinite construction’s blank-column quantifier and keep the dependence on D08 deterministic.

#### Worked check

Verify the assumptions on a boundary case. Supply an independent enumeration or hand calculation.

#### Effect on the claim

Give the exact replacement sentence for D09, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## D10

**Matching losses in union-closed families**

**Working paper** · D10 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](d10/paper.pdf) · [Editable manuscript](d10/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The scope below applies to this manuscript. Earlier or independent work may exist.

### Scope

A single bad family refutes a universal matching guarantee. Determining the size of the next-order loss requires estimates on the dense subfamily and the conditional fibres. The counterexample stands separately from that expansion.

### Review question

Prioritize the explicit counterexample. Require a separate audit of the dense subfamily and conditional fibres before featuring the second-order correction.

#### Worked check

Verify the assumptions on a boundary case. Supply an independent enumeration or hand calculation.

#### Effect on the claim

Give the exact replacement sentence for D10, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## D11

**Matching when every point is abundant**

**Companion study** · D11 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](d11/paper.pdf) · [Editable manuscript](d11/paper.tex) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

This study supplies a calculation, comparison or supporting argument for related work.

### Scope

Existence of one matched pair gives a fraction that can tend to zero as the family grows. A positive proportion requires a lower bound increasing with the population. The stronger bounded-deficit conclusion remains separate.

### Review question

Pair with D10. Preserve the distinction between one pair and a positive proportion. Require a proof for the stronger n/2−O(1) message before substituting it.

#### Worked check

Verify the assumptions on a boundary case. Supply an independent enumeration or hand calculation.

#### Effect on the claim

Give the exact replacement sentence for D11, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.
