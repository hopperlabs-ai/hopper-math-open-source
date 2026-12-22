# Complexity and graph cuts

[All papers](README.md) · [Correction history](../../../CORRECTIONS.md)

## X27

**Every-order rank bounds for restricted proof systems**

**Under assessment** · X27 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x27/paper.pdf) · [Editable manuscript](x27/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The proposed claim, its assumptions and its relation to earlier results are under assessment.

### Scope

The input must remain fixed when a proof quantifies over all orders. Allowing a new hard input after seeing the order would prove a weaker assertion. The corrected rank argument stays within the restricted certificate system.

### Review question

Trace the corrected inequality and selector count through both drafts and the round-six repairs. Require an independent end-to-end reading.

#### Worked check

State the precise restrictions of the model. Test one instance in which a single restriction is relaxed.

#### Effect on the claim

Give the exact replacement sentence for X27, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X28

**Repeated reads in oblivious branching programs**

**Under assessment** · X28 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x28/paper.pdf) · [Editable manuscript](x28/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The proposed claim, its assumptions and its relation to earlier results are under assessment.

### Scope

If the width is polynomial, its logarithm contributes an extra logarithmic factor when solving the width inequality for the read budget. The resulting correction has coefficient three on the iterated logarithm in the stated regime.

### Review question

Reconcile the corrected separation lemma and the round-six argument. Preserve joint credit and the read budget.

#### Worked check

State the precise restrictions of the model. Test one instance in which a single restriction is relaxed.

#### Effect on the claim

Give the exact replacement sentence for X28, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X29

**Depth-three bounds and dense lifts**

**Under assessment** · X29 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x29/paper.pdf) · [Editable manuscript](x29/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The proposed claim, its assumptions and its relation to earlier results are under assessment.

### Scope

A dense lift can change depth or introduce interaction between previously disjoint variables. Each rank bound therefore retains the depth and multilinearity restrictions under which it was obtained. There is no unrestricted complexity separation.

### Review question

Check the depth and multilinearity restrictions independently for each step. Do not extrapolate to unrestricted P versus NP.

#### Worked check

State the precise restrictions of the model. Test one instance in which a single restriction is relaxed.

#### Effect on the claim

Give the exact replacement sentence for X29, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X30

**Cutwidth for graphs of degrees four and five**

**Under assessment** · X30 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x30/paper.pdf) · [Editable manuscript](x30/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The proposed claim, its assumptions and its relation to earlier results are under assessment.

### Scope

A layout gives a nested family of prefix cuts. Two independently good cuts need not be nested. Controlling every cut in one ordering is the additional demand beyond bisection.

### Review question

Check the all-prefix ordering and asymptotic range. Compare the weighted variant in X24 and distinguish bisection width.

#### Worked check

State the precise restrictions of the model. Test one instance in which a single restriction is relaxed.

#### Effect on the claim

Give the exact replacement sentence for X30, the source page or computation supporting it, and any remaining assumption. Identify an earlier result that already covers part of the claim.

### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.

---

## X31

**Catalytic complexity on the finite ladder**

**Open question** · X31 · 21 December 2026 · AI-assisted · No external peer review recorded

[Read the paper](x31/paper.pdf) · [Editable manuscript](x31/paper.md) · [Collection](README.md) · [Corrections](../../../CORRECTIONS.md)

The central question remains open. Read the argument as a partial result or a test of the proposed approach.

### Scope

The reported intervals permit either a plateau or a strict decrease. A fall occurs exactly when the second value is four or a later value is two, conditional on those intervals. The revised proof gives a finite exclusion certificate criterion.

### Can the catalytic minimum fall on the finite ladder?

### Abstract

The detailed bounds have an equality case that permits a plateau. We give the precise condition under which the minimum must fall and describe what a finite search would have to certify. The move list stays fixed throughout.

### The two possibilities

Let k(L) be the least number of auxiliary rows that join the prescribed endpoints under the basic quadratic and frozen-triangle moves. Assume k(1) = 2, k(2) lies between 3 and 4, and every later value lies between 2 and 3. A decrease occurs exactly when k(2) = 4 or some later value is 2.

### Proof and finite certificate

If k(2) = 4 the next value is smaller. Otherwise k(2) = 3. If a later value is 2, take the first such value. Its predecessor is 3. If neither condition holds the sequence is 2,3,3,3 and so on. The reported intervals alone cannot decide between these possibilities.

At a fixed size and loan W, list the reachable tables from the enlarged starting table. If the target is absent, a closed set containing the start and excluding the target certifies failure. Induction on path length proves the assertion. Completeness of a three-row exclusion requires checking all admissible W, including those with nonzero boundary coordinates.

### Scope of the argument

Retain the interval result as conditional on the reported bounds. A failed restricted search cannot decide the unrestricted strict decrease.

### Questions for the next draft

#### X31-1 · Move convention

Insert the row decoder, generators in both orientations, endpoint tables and idle-row rule. Distinguish the basic moves from each enlarged list.

#### X31-2 · Size two

Supply a three-row path or closed reachable sets for every three-row candidate. Justify every quotient by a symmetry of both endpoints and the move list.

#### X31-3 · Later sizes

Give a two-row walk at a later size or prove the corresponding obstruction. Check block transport and restoration in the claimed uniform three-row schedule.



### Publication record

First public working collection, edition 1. Cite the paper code and this dated release. Historical labels in the text describe the stage of the underlying manuscript. References to earlier calculations and formal checks apply only to the statements they cover. The complete experimental environments are outside this release.

HopperLabs Mathematics · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its original terms.
