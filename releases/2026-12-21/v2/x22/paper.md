> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-20.md#x22).

# Positive support and Eisenstein crossings

Positive support prevents formal cancellations that are available for signed cycles. We trace the passage from restrictions on determinants to a count of pieces under the specified crossing equations. Removing positivity, changing multiplicity conventions or enlarging the extension space reopens the minimization. Compare the distinct admissibility tests of X21 and J05.

## At least 80 pieces in a positive component

Working draft, 21 December 2026. **Scope** — the first-order Weil equations for the Eisenstein eightfold arrangement of 104 double cosets, with any of the six unit determinants. Weights are strictly positive on the chosen pieces and only crossings among those pieces may be used. No invariance of the support or the weights is assumed. The finite checks below use the archived crossing lists. See the separate audit for the completeness status.

## Claim

If every one of the 16 Weil directions is solvable, each nonempty connected component of the chosen graph has at least **80** vertices. Locally each vertex needs at least 15 neighbors, and all but four of the 104 classes need at least 16. This improves the rank bound of 69 in the minor moment argument. It does not assert that 80 is attainable. It does not apply to unrestricted zero-weight helpers or to signed weights.

## 1. Two projections and a bound on nearby mass

Fix one component of N vertices. Normalize its weights to probabilities p_g. Let P(g) be the 70-vector of the increasing minors of g, including 1 and d_g = det g. Write D(g,h) for its Hermitian inner product P(g)* P(h). Cauchy–Binet gives

    D(g,h) = det(I + g* h).

The squared norm of P(g) is 70, the sum of 1, 16, 36, 16 and 1. Omitting either the empty or the full coordinate gives a 69-vector v(g) of squared norm 69. The equations imply, for either choice,

    Σ_g p_g v(g) v(g)* = I₆₉.                                      (1)

For completeness, the moment argument is short. A crossing h−g = a bᵀ supplies opposite multiples of R = a b* at its ends. Choose a cofactor for the first column of a square submatrix [a | g] and a cofactor for the first row of a square submatrix formed by stacking b* above conjugate(g). Evaluate their outer functional on R. This is the product of the two determinants, unchanged at h because only multiples of the first column and first row have been added. Summing the equations therefore kills every edge.

Write M(A,B;C,F) for the weighted product of the minor on A,B and the conjugate minor on C,F. For the first cofactor choose rows (i,A), columns B after the initial column. For the second choose rows C below the initial row and columns (j,F). Evaluating the summed functional at input Eᵢⱼ gives

    M(A,B;C,F) = M((i,A),(j,B);(i,C),(j,F))

when i is outside A and j outside F. Repeated rows or columns mean zero. This extends the empty diagonal, of value one, to every diagonal. For unequal minors both of size less than four, choose i in C minus A or j in B minus F. At least one difference is nonempty, or containment and the equal row and column sizes would force equality. The other new index can be chosen freely outside the required set. If one minor is full and the other is nonempty and proper, remove a common row and column and apply the same identity backwards. The only uncontrolled pair is empty against full, which disappears in either deletion. This proves (1).

Let x_g = 1/p_g − 69 and f(x) = x/(69+x). The matrix whose g-th column is √p_g v(g) has orthonormal rows. Its Gram matrix is an orthogonal projection. Subtract that projection from the identity and conjugate by the diagonal matrix with entries 1/√p_g. We obtain two positive semidefinite matrices with common diagonal x_g and off-diagonal entries −K(g,h), where

    K(g,h) = D(g,h) − 1      or      D(g,h) − conjugate(d_g) d_h.

In particular x_g ≥ 0, f(x_g) = 1 − 69p_g, and

    Σ_g p_g x_g = Σ_g f(x_g) = N − 69.                          (2)

Write B(g) for g together with its selected neighbors. Every minor is affine along a rank-one line since all terms with two replacement columns vanish. Consequently v(h) for h in B(g) lies in the span of v(g) and its 16 first coordinate derivatives. Taking the trace of (1) on that subspace gives

    69 Σ_{h in B(g)} p_h ≤ 17.                                  (3)

## 2. A local inequality and its global consequence

The two finite checks below establish at every selected vertex g that

    Σ_{h in B(g)} f(x_h) + (2/25)x_g ≥ 408/125.                 (4)

Multiply by p_g and sum over g. Since adjacency is symmetric, the left side becomes

    Σ_h f(x_h) Σ_{g in B(h)} p_g  +  (2/25)(N−69)
      ≤ (17/69 + 2/25)(N−69) = (563/1725)(N−69)

by (2) and (3). But 408/125 is strictly larger than 10 times 563/1725. Thus N−69 > 10, proving the claimed integer bound.

## 3. Degree test

At a vertex g put T_g(φ) = φ − g φᵀ conjugate(g). Since p_g is nonzero, the span of the residues on the selected edges contains im T_g. This image has dimension 14. Its quotient in the output is a plane. For a line L of that quotient collect the residues with projection in L, including the zero projections.

* In every representative the residues projecting to zero span dimension less than 14. Hence 14 incident edges cannot suffice.
* A 15-dimensional span containing im T_g projects onto a line. In all classes except 25, 64, 71 and 72, each collection above has rank at most 14. Thus those classes need at least 16 incident edges. The exceptional classes retain the bound 15.

There are only finitely many collections to check. A line containing no nonzero projection gives just the zero group. The two programs do this over the Eisenstein field and by restriction of scalars to the rationals, respectively. The latter recognizes each complex quotient line as a rational plane by its six proportional two-minors.

## 4. Finite proof of (4)

Fix a representative g. Let d be the proved degree bound 15 or 16. Sort the x-values of the actual neighbors from smallest to largest. It suffices to bound the first d of them, since f is increasing and nonnegative.

If x_g ≥ 37, already f(37) + (2/25)37 > 408/125. Otherwise place x_g in [a/10,(a+1)/10] with a an integer from 0 to 369. Set b = (a+1)/10. Test the positive integer thresholds t from 1 through 32 together with 34, 36, 38, 40, 42, 45, 48, 51, 55, 59, 63 and 68.

A candidate neighbor h with x_h ≤ t must have

    M_h = max over the two K of |K(g,h)|² ≤ b t.                (5)

This is a two-by-two principal minor. For two such candidates h,l, put u = K(g,h), v = K(g,l), w = K(h,l), always using the same choice of K throughout a test. For any B ≥ b the matrix on g,h,l with diagonal B,t,t and off-diagonal entries −u,−v,−w above the diagonal is positive semidefinite, since we have only added nonnegative diagonal entries. In particular both

    |w|² ≤ t²
    B(t²−|w|²) ≥ t(|u|²+|v|²) + 2 Re(u w conjugate(v))           (6)

are necessary. A violation for either choice of K proves incompatibility.

Order candidates by M_h, determinant exponent and the row-major integer pairs for twice the entries in the basis 1,√−3. Put each in the first group all of whose members are incompatible with it by (6), starting a new group if needed. At most one actual neighbor of value ≤ t can belong to any group. Therefore, if the prefix satisfying (5) meets only c groups, the (c+1)-st and all later neighbor values exceed t. Only the first d group starts matter. The choice of order or of partition need not be optimal.

The programs reuse the same partition for consecutive grid intervals, always with B at least b. Their successive B values are 1 through 15, then 17, 20, 24, 30 and 37. A tighter check sets B = b if the first estimate does not suffice. This occurs once, for representative 25 and a = 90. Every threshold gives a lower bound for each applicable order statistic. For each of the d slots take the largest such bound, or zero, calling the result t_j. Then the left side of (4) is at least

    a/(690+a) + a/125 + Σ_{j=1}^d t_j/(69+t_j).                  (7)

Even rounding each summand down to millionths, the smallest bound was 3,271,898 millionths. The required number is 3,264,000. The second verifier uses fractions on all 5,550 intervals and checks the strict comparison directly.

## 5. Why 15 representatives suffice

Unit monomial row and column operations transport the residue equations and leave D and the determinant ratio unchanged. In addition, use complex conjugation, transpose and inversion.

* Conjugation conjugates all relevant quantities.
* Transpose preserves D and the determinant. It carries the obstruction image and residue lines by conjugate transpose, with φ replaced by its conjugate transpose.
* Inversion sends D(g,h) to D(g,h)/(conjugate(d_g)d_h) and inverts the determinant ratio. It therefore exchanges the two choices of K up to the same unit factor at each pair. These factors cancel in the product in (6). The obstruction satisfies T_{g⁻¹}(φᵀ) = −g⁻¹ T_g(φ) conjugate(g)⁻¹. The same output map transports the residue line since h⁻¹−g⁻¹ is a nonzero multiple of g⁻¹(h−g)g⁻¹. Inversion preserves the minor norm conditions by complementary minors and unit determinant.

All these operations preserve adjacency and carry the local tests to equivalent ones. They give 15 types among the 104 representatives. The verification uses explicit maps for every representative, so no classification of the abstract symmetry group is needed. Transport the partition from a representative, even if the target's own sorting would give different groups.

## 6. Verification

bound.py uses 4 by 4 determinants for inner products, two complex forms for the quotient and integer lower bounds. verify.py constructs the 70 minors directly, pairs them, forms rational quotient planes, reconstructs the partitions and checks (7) as a fraction. Its receipt counts 111,217 distinct neighbor-to-neighbor products. The table includes the worst interval for every representative.

inner.py also gives a short check excluding equality at 70 for a component with more than one unit determinant. In that case the full 70-row frame has invertible moment matrix. If N = 70 its whitened columns would be orthonormal. Write μ = Σ p_g d_g, s = conjugate(d_g) μ and δ = conjugate(d_g)d_h. Inverting the two extreme rows' moment block gives on each off-diagonal pair

    D(g,h) = A + δ conjugate(A),    A = (s−|s|²)/(1−|s|²).

For any given g and δ, all such D must be identical and D = δ conjugate(D). Taking the largest multiplicity passing this test for each δ and adding them gives at most five available neighbors at any g, by inner.json. This is below the required 14. The general proof of (4) does not rely on this special case.

Run with Python 3.11 or later, standard library only. The small companion directories containing the pinned reader, symmetry maps and exact arithmetic routines must stay alongside this directory.

These are private finite calculations and a written proof. They are not a Lean formalization, a priority determination or a solution of the higher-order deformation problem.
