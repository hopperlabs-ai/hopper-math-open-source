> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x23).

# Fermat grids, complete sections and projection gaps

Dominance of every triple projection gives a collection of simultaneous constraints. We isolate the numerical gap by following the passage from degree to intervals, then to configurations of sections. The final geometric exclusion must apply to all configurations surviving the arithmetic sieve. A complete search of the latter alone cannot supply the missing geometric implication.

## A gap in the projection degrees

**Hopper Mathematics · mathematical proofs and arithmetic checks · 21 December 2026 UTC**

## Result

Let \(Z\) be an irreducible closed threefold in six smooth complex plane curves of degree 420. Suppose it dominates the product of every three factors. Assume the results that the proof cites from three earlier notes on six plane curves, called here two pencils, the line tests and cubic interpolation: their trace, plane, weight, gonality and rank estimates, and their bound \(E>88200\) for five such curves. The third note is cited below also as the five-curve proof and as the trace and plane bounds. Then **no triple projection has degree between 176401 and 240000 inclusive**.

None of these notes is published, so the statement is conditional on them. Section and equation numbers cited from them below refer to the unpublished notes. The five-curve bound that is published in this collection is \(E\ge87571\), in G54.

The new exclusion holds without any Fermat equation or other automorphisms. The two ingredients are a five-factor bound and a restriction on the number of distinct values of the two targets. Under the same assumptions, in five such curves a threefold dominating all triples has projection degrees greater than 120000. In the interval just excluded for six curves, a five-curve example would have to use a short target list, of size at most 420. The five-factor bound forces any two targets in the six-factor problem to separate the sheets up to 240000. But above \(420^2\) this leaves at most one short list of the three, a contradiction on the other two.

A further set of notes, which is not published either, treats the Fermat curve \(F\) of degree 420. It asserts that an irreducible threefold in \(F^6\) with nonzero projection in any of the four rational character systems dominates every triple, with each triple degree greater than \(420^2\). The four systems are those of G40, Part I, Theorem 1, and the dominance of every triple is proved for them in G54, Part V, §1. The bound \(420^2\) is not in a published paper of this collection. If the assertion holds in addition to the assumptions above, then **each triple degree is at least 240001** for any such threefold. In particular the Segre degree is at least \(6\cdot20\cdot420^3\cdot240001\). The lower bound is on irreducible representatives. A signed sum of cycles may have cancellations, so this gives no corresponding lower bound on an integral Hodge index.

## Proof guide

1. The reductions, in the chapter *Reducing an interval of projection degrees*, establish a restriction rank of at least 240157 and split the two intervals by fibre multiplicities. The plane inputs and trace comparisons are as in the five-curve proof, two pencils and the line tests. The external section estimates are [Cools, D'Adderio, Jensen and Panizzut, Theorem 1](https://arxiv.org/pdf/1709.07254#page=1) and [Feyzbakhsh and Li, Theorem 5.5](https://link.springer.com/article/10.1007/s00029-021-00664-z). The latter is applied to semistable factors, with Serre duality for the upper half of the stated interval.
2. The block estimates, in the chapter *Blocks on low-degree plane components*, cover high multiplicities on lines, conics and components of degree up to four. The two split conics require distinguishing pairs of components from actual edges and applying a complementary mask on a full active block.
3. Binary interpolation, in the chapter *Binary interpolation for one distinct list*, treats the difficult case where one list is distinct and the other has multiplicity at most six. Transfer powers of a single general pencil. The minimal annihilating binary polynomial gives a family on the first plane curve. Its degree is bounded by the determinant of a contraction bundle. Using that relation as a test a second time raises the forced slope. The possible quadratic relation then reduces to a single projected graph. Three choices of projection recover a plane projectivity, incompatible with this interval.

## Verification and scope

The integer checker `interval-controls.js` covers 78593 entries in seven multiplicity rectangles, 148 intermediate endpoint estimates, the block inequalities, all three slope comparisons and 18 graph tests. Its saved output is `interval-controls.json`. The smallest direct rank margin is six. A discarded slope choice \(9/25\) gave a quadratic coefficient-degree upper estimate of 2100 against the required threshold 2075. The successful \(11/30\) gives 2000. The smallest graph margin is \(8426+1/7\). Reproduce with the following commands, run in the folder `files` published with this paper. It holds the checker, its saved output and their digests.

```sh
node interval-controls.js | diff -u interval-controls.json -
shasum -a 256 -c SHA256SUMS
```

The first command prints nothing when the checker reproduces its saved output. The folder also holds `chord-range.py`, the short Python program that counts the entries of the rectangles in which the chord estimate of §1 of the reductions is used below \(-1\). It needs only the standard library, takes no input and prints its saved output `chord-range.json`.

Two separate AI readers checked the binary method on paper. The second also checked the multiplicity cases, restriction estimate, component arguments and assembly. Neither found a substantive gap under the cited inputs. These results come without formal verification, external review or a priority claim. Establishing that the actual cycle map reaches the specified character spaces, determining its integral image, and finding the least possible projection degrees are separate problems. Larger intervals would require additional control on correspondences of low degree over a marked curve.

## Reducing an interval of projection degrees

**Hopper Mathematics · working mathematical proof · 21 December 2026 UTC**

Suppose an irreducible threefold in five smooth complex plane curves \(X,Q,R,A,B\) of degree 420 dominates every triple. Use \(E\) for the degree over \(XQR\), and \(n,N\) for the numbers of distinct \(A,B\) entries of the geometric generic fibre. The \(E\) ordered pairs are distinct, each \(A\)-entry occurring \(r\) times and each \(B\)-entry \(p\) times. Thus \(rn=pN=E\). Exchange the two planes as necessary to arrange \(r\ge p\). The pairs are transitive under generic conjugacy. A list is short when it has size at most 420, long otherwise.

**Theorem.**

1. Necessarily \(E>120000\).
2. If \(176400<E\le240000\), two long lists are impossible.

Here we reduce the proof to the block argument and binary interpolation. The latter uses §1 here, independently of the two conclusions. The only ingredients from the first five-curve bound used before the case analysis are the trace, plane, weight, gonality and rank estimates of the unpublished notes named under Result, plus their \(E>88200\) result to narrow the first interval. The theorem is conditional on these, as stated under Result.

## 1. Restriction rank and trace

Use \(T_v=(v+1)(v+2)/2\) for \(v\ge-1\) and the section bound \(f\) of §2 of cubic interpolation, linearly interpolating the nodes \(f(420v)=T_v\) for \(-1\le v\le418\), zero to the left and \(t-87570\) to the right. Write \(H_D(v),H_L(v)\) for ranks of plane degree-\(v\) evaluation on the two lists \(D,L\) respectively. Then \(H_D(v)\ge T_v-f(420v-n)\) for \(0\le v\le417\), and likewise on \(L\).

Over the field of \(Q,R\), let \(C\subset A\times B\) be the generic curve obtained by forgetting \(X\). Its generic second-plane fibre over \(A\) has at least 210 distinct points by §3 of cubic interpolation. We claim that the restriction rank of bidegree \((60,63)\) on \(C\) is at least **240157**. If the fibre has degree-63 evaluation rank at least 127, choose 127 independent monomials over the first curve's field and multiply by the \(T_{60}\) independent first-plane tests. This gives \(127T_{60}=240157\).

Otherwise the fibre is collinear. Indeed a line with 64 of its points and at least 63 outside it gives rank 127 by separating the outside points with degree 62 and multiplying by that line. Thus if a line has 64 it has at least all but 62, which makes such a line unique since \(210>2\cdot62+1\). By transitivity it holds all. If there is no such line, select 127 points. From each point pair the other 126 into 63 pairs in different directions by grouping equal directions consecutively and pairing positions 63 apart. Multiplying the joining lines separates the chosen point, giving rank 127 again.

In the collinear case the varying line gives a morphism from \(A\) to the dual plane of hyperplane degree at least 419 by gonality. It must vary by dominance on \(B\). A bidegree equation vanishing on \(C\) vanishes on the entire generic line since \(63<210\). The multiplication subbundle argument of §3 there gives rank at least
\[
              T_{60}T_{63}-\lfloor f(420\cdot60-419)\rfloor T_{62}
                             =244000 .
\]
This finishes the restriction estimate.

Recall the trace consequence of §§1–2 of two pencils. An equation of bidegree \((c,u)\) of the pairs on an independent \(X\)-slice, defined over that slice's field, vanishes identically on all current pairs or vanishes nowhere on them, by transitivity after adjoining an independent parameter. In the second case, with \(v=418-c-p,\ w=418-u-r\) nonnegative, necessarily
\[
                  rH_D(v)+pH_L(w)\le E .                             \qquad(\text{1})
\]
Indeed multiply the equation by tests in bidegrees \((v,r-1)\) and \((p-1,w)\). In the transverse two-form trace the two evaluation spaces are orthogonal for invertible diagonal weights on the edges. Pencil monomials separating the neighbours in each row and column give the two lower bounds in (1). By the chord estimate there, a sufficient condition for contradiction is
\[
        \frac E{420}\left(419-c-u-r-p-\frac E{840}(1/r+1/p)\right)
                                       >\frac{r+p}{8}.               \qquad(\text{2})
\]
All uses have the bracket at least four and \(r,p\le E/419\).

With \(P(z)=(z+1)(z+2)/2\), the chord estimate is the inequality \(f(420z)\le P(z)+1/8\), applied at \(z=v-n/420\) and at \(z=w-N/420\). For \(-1\le z\le418\) it holds because \(f(420z)\) interpolates the values of \(P\) at consecutive integers, and a chord of \(P\) over a unit interval lies at most \(1/8\) above \(P\). For \(z\le-1\) it holds because \(f(420z)=0\) and \(P(z)+1/8=(z+3/2)^2/2\ge0\). The second range is needed here. With \(E\) at the upper endpoint of its interval, one of the two arguments is below \(-1\) in 503 of the 78593 entries of the multiplicity rectangles checked for (2), the least value being about \(-77.7\). This count is computed in exact rational arithmetic by the program `chord-range.py`, with saved output `chord-range.json`.

If full support is excluded in bidegree \((60,63)\), all equations of the independent slice in this degree propagate to \(C\), by applying the first case to a basis of its evaluation kernel over that slice's field. This bounds the restriction rank by \(E\), contradicting the estimate above whenever \(E\le240000\). If the equation is instead a least-degree form through just the first list on the independent slice, it always has full support since the marked points of \(A\) vary with \(X\) on the fixed plane curve.

## 2. One-list bounds

As in two pencils and the line tests, each short list has size 419 or 420 on a line, and every long list has size at least 832. These one-list facts are independent of the upper bound on \(E\). The following are useful slightly larger ranges for a list of size \(n\) and least containing degree \(a\).

| Size at most | Bound for \(a\) |
|---:|---:|
|827|1|
|991|2|
|2016|4|
|2962|7|

The union with an independent slice is Cayley–Bacharach for degree 417 by one-form trace. For the last two rows its least degree \(m\) is at most 9 or 14 respectively, since \(2\cdot2016<10(420-10)\) and \(2\cdot2962<15(420-15)\). The two-slice argument in §1 of two pencils gives \(m=2a\), since \(n>m^2\). Thus in all these ranges
\[
                          a(420-2a)\le n\le420a .                    \qquad(\text{3})
\]
A least form over the generic field is irreducible there by transitivity. Its geometric components are conjugate and have disjoint sets of marks since otherwise all marks would be on component intersections, impossible for \(n>a^2\).

We use the following sharper form of (1) for \((c,u)=(a,0)\). Set \(b=417-v=a+p-1\). Riemann–Roch gives
\[
  H_D(v)=n+T_b-h^0\big(\mathcal O_A(bH+D)\big)
                    \ \ge\ n-\{T_{a+b}-T_b\}                         \qquad(\text{4})
\]
in the ranges used, since \(D\) is contained in a degree-\(a\) plane section and \(a+b<420\). We use \(H\) for a line class on \(A\) and \(D\) also for the reduced divisor.

## 3. The first interval, \(88200<E\le120000\)

For \(1\le p\le r\le144\), use (2) with \((c,u)=(60,63)\). The bracket exceeds six. For this and the following checks on rectangles it suffices to evaluate the upper endpoint of \(E\) and both endpoints of each multiplicity interval, since \(w+E/(840w)\) is convex for positive \(w\). This contradicts propagation as in §1.

For \(r\ge145\) one has \(n\le827\), so \(a=1,\ n=419\) or 420 and \(r\le286\). Use \((c,u)=(1,0)\). Two short lists are excluded by §3 of the line tests, so \(N\ge832,\ p\le144\).

* For \(2\le p\le120\), use (2). The bracket exceeds ten. For \(p=1,\ 145\le r\le209\) it exceeds 64.
* For \(p=1,\ 210\le r\le286\), we have \(N=E\ge419r>420(418-r)\), so \(H_L(418-r)=T_{418-r}\). In (4) the per-row deficit is at most \(T_2-T_1=3\), and \(T_{132}>3\cdot286\), contradicting (1).
* For \(121\le p\le144\), \(N\le991\) forces the long list onto a conic by §2. This is case I of the block argument.

Thus the first interval is impossible.

## 4. Two long lists, \(176400<E\le240000\)

Here \(n,N\ge832\), so \(r\le288\).

## 4.1. The smaller multiplicity equals one

* For \(1\le r\le6\) apply binary interpolation.
* For \(7\le r\le80\), use \((c,u)=(60,63)\) directly in (1). A lower bound for the rank excess is
\[
        r\{T_{357}-f(420\cdot357-E/r)\}
                       +T_{355-r}-f(420(355-r)-E)-E .
\]
This is concave in \(E\). The minimum for the 74 integer choices of \(r\) at both endpoints is \(1037+3/7\) by exact enumeration in `interval-controls.js`. This again contradicts propagation.
* For \(81\le r\le144\), \(n\le2962\) gives \(a\le7\). For \(145\le r\le288\), \(n\le1655\) gives \(a\le4\). Use \((c,u)=(a,0)\). By (4) the first term of (1) is at least \(E-r(T_{2a}-T_a)\), while the second term is exactly \(T_{418-r}\) since \(N=E>420^2\). In the first range \(T_{274}>144(T_{14}-T_7)\), and in the second \(T_{130}=8646>288(T_8-T_4)=8640\).

## 4.2. Both multiplicities at least two

When \(r\le144\), (2) for \((60,63)\) has bracket greater than four and excludes full support, contradicting §1. Suppose henceforth \(r\ge145\), so \(a\le4\). Use \((c,u)=(a,0)\).

* For \(3\le p\le118\), the bracket in (2) exceeds five. For \(p=2,\ r\le210\) it exceeds 58.
* For \(p=2,\ r\ge211\), the first term of (1) is at least \(E-r(T_{2a+1}-T_{a+1})\) by (4). The second term is \(2T_{418-r}\) since \(N=rn/2\ge416r>420(418-r)\). Thus \(2T_{130}>288(T_9-T_5)\) suffices.
* For \(119\le p\le r\), \(N\le2016\), so both least degrees are in \(\{2,3,4\}\). If \(a\ge3\), then \(n\ge1242,\ r\le193\) and (2) has bracket greater than 26. Thus it remains only to handle \(a=2\), with the other degree in \(\{2,3,4\}\). This is case II of the block argument.

This completes the reductions. \(\square\)

## 5. Six factors

Let an irreducible threefold in six smooth complex plane curves of degree 420 dominate all triples. If a projection to a fixed base triple has degree \(E\le240000\), keep this base and any two of the three target coordinates. The five-factor image has degree greater than 120000 over the base by the first assertion. Its degree divides \(E\) and so equals \(E\). Thus each pair separates the sheets. If \(E>420^2\), there cannot be two short lists since they would give at most \(420^2\) pairs. There must then be two long lists, excluded by the second assertion. We have proved the interval exclusion for six factors.

## Blocks on low-degree plane components

**Hopper Mathematics · working mathematical proof · 21 December 2026 UTC**

Continue the interval reductions. We exclude the following two remaining cases. The first and second least containing degrees are now called \(a,b\). Each row has \(r\) neighbours and each column has \(p\).

* I. \(a=1,\ b=2,\ r\le286,\ p\le144\).
* II. \(a=2,\ 2\le b\le4,\ r,p\le288\). Here \(p\le193\) when \(b=3\) and \(p\le145\) when \(b=4\), by (3) of the reductions.

## 1. A component calculation

Work over the geometric generic field. Choose incident components of degrees \(e,f\) of the two respective least forms. Write \(I,J\) for the marks on them. There are \(a/e,b/f\) components respectively, all with equal numbers of marks on each side, by transitivity. No mark belongs to two components of the same side, as explained in §2 of the reductions. Hence
\[
           (420-2a)e\le |I|\le420e,\qquad
           (420-2b)f\le |J|\le420f .
\]
In the transverse wedge trace multiply the first test by the independent first list's degree-\(a\) form. This gives zero on the independent slice. Multiply the present tests on both sides by all the other components on their respective sides to isolate the chosen block. Just as in the line tests, absorb the nonzero frame and test factors on the block into the entries of \(P\). We obtain
\[
              W=P U_J(417-b+f)\subset V=U_I(417-2a+e)^\perp ,        \qquad(\text{1})
\]
with \(U\) the indicated evaluation spaces and \(P\) supported exactly on the edges in \(I\times J\). All entries there on the graph are nonzero by triple dominance. The maximum column weight in this block will be denoted by \(p_0\le p\).

Each nonzero relation on the second evaluations needs at least \(f(420-b)\) entries, so it has at most \(bf\) zeros in \(J\). In fact its support needs more than \(f(f-1)\) points just by products of lines, so its least degree is \(f\) by Bézout. Apply the plane estimate (1) in two pencils with degree parameter \(420-b+f\). Its size threshold holds since \(|J|\le1680\). The same argument on the first side gives minimum weight
\[
            \delta=e(420-2a),\qquad \dim V\le |I|-\delta+1\le2ae+1.
\]
The dimension follows by projecting away any \(\delta-1\) positions. The image \(W\) is nonzero since a nonzero row of \(P\) has weight at most \(288<f(420-b)\).

Choose basis rows for \(W\) as in §2 of the line tests, and let \(K_0\) be the columns of \(P\) zero there. Then
\[
                  |K_0|\ge |J|(1-p_0/\delta)^{2ae+1}.
\]
Indeed while a basis has not been reached a nonzero vector in \(W\) vanishing on the already chosen rows offers at least \(\delta\) choices for the next row. Use averaging to keep as many common zero columns as possible. Interpolating the columns of \(P\) by \(W\) on these rows gives a matrix \(T\) zero on \(K_0\), with every row of \(P-T\) a relation on the second evaluations. Counting nonzeros on \(K_0\), the weight of any column of \(T\) is at most
\[
                     p_0+p_0 |K_0|/(|K_0|-bf)                         \qquad(\text{2})
\]
if \(|K_0|>bf\). A bound strictly below \(\delta\) contradicts \(W\ne0\).

## 2. All but one type of block

Case I and every block of case II with \(e=1,\ p_0\le145\) are impossible. Indeed \(\delta\ge416,\ 2ae+1\le5\), so
\[
                |K_0|\ge412f(271/416)^5>48f,
                \qquad 145+145\cdot48/44<416.
\]
For case II with \(e=2\) we have \(\delta=832,\ 2ae+1=9\). When \(b=2\) use
\[
                 |K_0|\ge416f(544/832)^9>9f,\qquad
                         288+288\cdot9/7<832 .
\]
When \(b\ge3\) use
\[
                |K_0|\ge412f(639/832)^9>38f,\qquad
                         193+193\cdot38/34<832 .
\]

It remains to take \(a=2,\ e=1\) with \(p_0>145\). The columns of the whole graph either all meet both row components or all meet just one, by transitivity. In the first case the stabilizer of a column acts transitively on its neighbours, so its two weights would each be \(p/2\le144\). Thus every column is assigned to a single row component. In particular \(p=p_0>145\) and \(b\le3\).

On each second component the stabilizer is transitive on the marks there. Thus if some are assigned to each of the two row lines, exactly half go to each. At least \(|J|/2\ge207 f\) columns of the block then vanish identically, so \(|K_0|\ge207 f\). For \(b=3\) we have
\[
                            193+193\cdot207/204<416 .
\]
For \(b=2\) the crude bound (2) with \(p_0\le288\) need not suffice. If \(b=2\) and the second conic is irreducible, interchange the two lists and use the already proved smooth first conic calculation.
If every second component as a whole is assigned to just one row line, the induced equivariant surjection of component sets has equal-sized fibres. This requires \(b/f\) to be even, hence \(b=2,\ f=1\). Thus in all remaining cases both conics split.

## 3. Two split conics

Repeat the same analysis with the two sides interchanged. We may assume that every row meets one column component, and every column meets one row component. On the chosen incident pair of lines the graph uses either all or half of the labels of each side by component-stabilizer transitivity. In the latter statement the two proportions are equal: the set of incident pairs of components is equivariant and both component sets are transitive of size two. There are either two or four incident pairs, and the edges themselves form one orbit on the full graph. Each edge in the chosen block uses a row with all \(r\) neighbours there and a column with all \(p\) neighbours there. So each block has the same number of active rows and the same number of active columns as its conjugate blocks.

By §1 of the line tests, each component has 419 or 420 marks, simple on its line. If only half the labels are active on each side of the block, both weights are at most 210 and the line block lemma in §2 there applies directly to (1). The row-side multiplier has degree three, consisting of a companion conic and the complementary line. The column-side multiplier has degree one. This forces zero on an incident block, impossible.

If the whole block is active, \(r/p=|J|/|I|\). Since both lengths are 419 or 420, either both weights are at most 210, again impossible by the block lemma, or both are at least 211. Indeed \(420/419<211/210\). In the latter case use the complementary mask. Choose the two transverse derivatives so any residual point of the second line is constant in those directions, possible by §1 of the line tests. Rebuild (1) with the remaining base direction as the independent parameter. The companion still misses the current marks by variation along every factor. The unmasked full minor matrix has inclusion (1): on the column side each derivative annihilates the canonical tests by the Abel relation after adding that fixed residual. Multiplication by the complementary line on the column side only restricts the tests. Thus the omitted entries alone also give inclusion (1). They have weights at most \(420-211=209\), so the block lemma forces all those full entries to vanish.

But on any active row the full minor, after removing fixed nonzero frame and multiplier factors on the marked points, has a numerator of degree at most one in the second line coordinate, by (3) of §2 of the line tests. It is not identically zero since the row has a marked edge. There are at least \(419-288\) omissions in that row. This contradiction completes both cases. \(\square\)

## Binary interpolation for one distinct list

**Hopper Mathematics · working mathematical proof · 21 December 2026 UTC**

Let \(X,Q,R,A,B\) be five smooth complex plane curves of degree \(d=420\). Take an irreducible closed threefold in their product dominant on every triple. Over the base \(XQR\) let the generic degree be \(E\), and take the graph of the geometric generic pairs \((a,b)\) on \(A,B\). Suppose every \(b\) is distinct, and each distinct first coordinate occurs with exactly \(r\) different second coordinates. As usual the edges, and each list, are transitive under the Galois group of the base.

**Theorem.** If \(1\le r\le6\), then
\[
                          176400<E\le240000
\]
is impossible.

We use the trace and plane bounds and the full-support observation of two pencils. The modification here uses powers of a **single general pencil on \(B\)**. A short binary relation puts all the prescribed values into a small divisor on \(A\times\mathbb P^1\). Applying interpolation again to this divisor sharply reduces the degree of the relation.

## 1. Transfer of a pencil

Let \(H\) be the plane class on \(A\), \(T_k=(k+1)(k+2)/2\), \(g-1=87570\) and \(f\) the convex section bound from §2 of the trace and plane bounds. Thus \(f\) interpolates \((420k,T_k)\) linearly for \(-1\le k\le418\), is zero to the left, and equals \(t-87570\) to the right. Choose a general pencil of linear forms on \(B\), giving a morphism \(z:B\to\mathbb P^1\) without base points, of degree 420. It separates the finite marked list. Write \(V_j\) for binary forms of degree \(j\) and \(j\ge r-1\). On \(A\) let
\[
   E_j=\ker\left(\mathcal O_A\otimes V_j\longrightarrow
                             \bigoplus_{(a,b)}\mathbb C_a\right),
                        \qquad F_j=E_j^\vee .
\]
The maps evaluate on \(z(b)\) at the point \(a\), choosing any frames. They are surjective since at each \(a\) the \(r\) evaluations are independent. The degree of \(F_j\) is \(E\). It contains the trivial dual bundle with simple poles allowed in the span of the \(r\) evaluation tensors \(z(b)^j\) at each \(a\). Its slopes are nonnegative by generic generation. Write \(l_j\) for its largest Harder–Narasimhan slope.

Use ordinary plane equations of bidegree \((c,u)\), with coefficients over the field of the independent slice in the \(X\)-direction. Suppose an equation vanishes at every edge of the independent slice and has full support on the current edges. Put \(k=417-c,\ p=417-u-j\). Multiplication by this equation in the transverse trace gives weighted orthogonality on all \(E\) coordinates between the evaluations of \(H^0(kH)\otimes V_j\) and the degree-\(p\) evaluations on the distinct second-plane points. Exactly as in §4 of the trace and plane bounds, the first rank is \((j+1)T_k-h^0(E_j(kH))\). The second is at least \(T_p-f(420p-E)\).

If \(l_j\le\theta E\) and \([420k-\theta E,420k]\subset[420,174720]\), the semistable section bound and its dual in that section apply to each factor of \(E_j(kH)\). Writing \(P(v)=(v/420+1)(v/420+2)/2\), the convex chord across this interval bounds the first rank below by \(\{T_k-P(420k-\theta E)\}/\theta\). This uses the rank-weighted slope sum \(E\) for \(F_j\). The excess of the two ranks over \(E\) is thus at least
\[
             E\left(\frac{k+3/2}{420}-1\right)
             -\frac{\theta E^2}{2\cdot420^2}
             +T_p-f(420p-E).                                        \qquad(\text{1})
\]
Positive excess contradicts full support.

The three uses of (1) are as follows. The last columns give floors of the exact bounds at the two endpoints. Concavity in \(E\) and the slope interval condition are checked in the arithmetic program `interval-controls.js`.

| \(j\) | \(c\) | \(u\) | \(\theta\) | 176400 | 240000 |
|---:|---:|---:|---:|---:|---:|
|34|60|63|\(1/10\)|17031|211|
|34|16|9|\(11/30\)|30810|636|
|2|4|2|\(1/2\)|39495|1129|

In each row, if the proposed upper bound on \(l_j\) holds, all such equations **propagate** to the generic curve \(C\subset A\times B\) obtained on forgetting \(X\) and fixing \(Q,R\). Indeed every equation defined over the independent field either has full support or vanishes everywhere on the current list, by transitivity after regular extension. Test a basis of the evaluation kernel over the independent field. The conclusion applies to all elements of the kernel after scalar extension, including geometrically constructed equations. As \(X\) varies, the pairs are dense in \(C\). This is the propagation argument of the two unpublished notes cited at the start of this chapter.

By the restriction estimate, the first propagation is impossible since \(240157>E\). Therefore \(l_{34}>E/10\).

## 2. A binary relation and its degree on the first curve

We give the argument for \(j=34,\ l_j>E/10,\ r\le6\), and later for \(j=2,\ l_j>E/2,\ r\le2\). Let \(U\) be the maximal destabilizing subbundle of \(F_j\), so it is semistable of slope \(l_j\). For \(r-1\le i\le j\) contract by all binary forms of degree \(j-i\) and take the saturated span \(W_i\) in \(F_i\). Its rank \(s_i\) satisfies
\[
           0\le -\deg W_{i,0}\le E-s_i l_j,\qquad
     W_{i,0}= W_i\cap(\mathcal O_A\otimes V_i^\vee).                 \qquad(\text{2})
\]
Contractions are defined because an allowed pole direction maps to a multiple of the corresponding lower evaluation tensor. Before saturation the span is a torsion-free quotient of a sum of copies of \(U\), giving the lower bound \(s_i l_j\) on degree. Saturation can only increase degree. The pole quotient has length at most \(E\), and the intersection \(W_{i,0}\) is saturated in the trivial bundle. This proves (2).

At the generic point of \(A\), let \(I_i\subset V_i\) be the forms annihilating all contractions of \(U\) to degree \(i\), defined also at the smaller degrees by ordinary tensor contraction over the function field. Equivalently \(P\in I_i\) if and only if \(P V_{j-i}\) annihilates \(U\). These spaces form an ideal up to degree \(j\). Let \(t\) be the smallest degree with \(I_t\ne0\). Then \(t\ge1\), and \(t\le9\) for \(j=34\) by (2) at \(i=9\), since \(s_9<10\). For \(j=2\) use (2) at \(i=1\) to get \(t=1\).

Choose a nonzero \(P\in I_t\). One has
\[
                 I_i=P V_{i-t}\qquad(t\le i\le j+1-t).                \qquad(\text{3})
\]
Indeed if \(B_0\in I_i\) is not a multiple of \(P\), divide both by their greatest common factor of degree \(a<t\). The coprime binary forms of degrees \(t-a,i-a\) generate every binary form of degree at least \(t+i-2a-1\) by the two-generator resolution, or the single syzygy and dimension count. Since \(j-a\) is at least this large, the common factor times every form of degree \(j-a\) annihilates \(U\). That contradicts minimality of \(t\). This proves (3), in particular uniqueness of the direction of \(P\). It defines a morphism \(A\to\mathbb P(V_t)\). Write \(L\) for its hyperplane bundle and \(\beta=\deg L\).

At each marked edge the residue of some local section of \(U\) has nonzero coefficient on the corresponding evaluation tensor. In fact some coefficient occurs since the positive-degree \(U\) cannot lie in the trivial bundle. The set of these edges is Galois-invariant by uniqueness of \(U\) and independence of the pole directions, so all edges occur. Take \(i=j+1-\max(t,r)\), which lies in (3) and is at least \(r-1\) in the cases above. At any edge contract by a degree-\((j-i)\) form vanishing at the other \(r-1\) neighbours and nonzero at that edge. Multiplying by a uniformizer then gives its evaluation tensor \(z(b)^i\) in the fibre of \(W_{i,0}\).

By (3), \(W_{i,0}\) is the annihilator of the image of
\[
            L^{-1}\otimes V_{i-t}\longrightarrow\mathcal O_A\otimes V_i
\]
given by multiplication by \(P\). The assertion extends to every point by saturation since the multiplication has full rank on every fibre. Thus at every marked point the polynomial \(P(a,\cdot)\) vanishes at all \(r\) neighbours' pencil values. Hence \(r\le t\), and \(i=j+1-t\). The determinant of this multiplication sequence gives \(-\deg W_{i,0}=(i-t+1)\beta\), and its rank is \(s_i=t\). By (2),
\[
                  (j-2t+2)\beta\le E-t l_j .                        \qquad(\text{4})
\]
This uses no assumption that a generic polynomial in the family has distinct roots. We have \(\beta>0\), since a constant polynomial direction would put the entire second list over at most \(t\) pencil values.

## 3. Two improvements of the slope bound

For \(j=34\), (4) gives
\[
              \beta < \frac{240000(1-t/10)}{36-2t}
                      \le \frac{216000}{34}<17(420-17).
\]
By the generated line bundle bound of §5 there, \(L\) embeds in \(\mathcal O_A(16H)\). The relation \(P(a,z(b))=0\) therefore gives a plane equation of bidegree \((16,t)\), nonzero on a generic first-plane fibre over \(A\). Indeed each coefficient lifts by plane restriction, and the bundle embedding is nonzero generically. Multiply by all second-plane forms of degree \(9-t\) to test bidegree \((16,9)\).

If \(l_{34}\le11E/30\), propagation in the second row of the table would put the whole generic fibre of \(C\to A\) over at most \(t\) projected pencil values. Take the initial pencil general so that at least 210 distinct points on that fibre have distinct images. This is possible since there are at least 210 by the restriction argument, and the condition is open on pencils, including over the generic field. The general fixed complex pencils used here can be chosen to satisfy both separations simultaneously. This contradiction yields
\[
                           l_{34}>11E/30 .
\]
Now \(t\le2\) by (2)–(4), using the very same \(U,P\). If \(t=1\), then \(r=1\) and we have a graph over \(A\), of degree
\[
                          \beta<240000\cdot19/(30\cdot34)<11(420-11).
\]
If \(t=2\), then \(r\le2\) and \(\beta<240000\cdot8/(30\cdot32)=2000<5(420-5)\). The relation can therefore be tested in bidegree \((4,2)\). The same fibre argument precludes propagation. The third row of the table gives \(l_2>E/2\).

Still in the case \(t=2\), use §2 for \(j=2\). Its relation has degree one, so \(r=1\). This produces a morphism \(\phi:A\to\mathbb P^1\) carrying every first point to the projected second point, with degree \(\beta'<E/4\) by (4). The earlier quadratic relation vanishes identically along this graph. Indeed on substitution it has line bundle of degree \(\beta+2\beta'<E\) and vanishes at \(E\) distinct first points. Consequently \(\beta'\le\beta\). For example, restrict the effective divisor of the earlier relation on \(A\times\mathbb P^1\), containing the graph, to a general horizontal copy of \(A\).

Thus in either case \(r=1\) and a morphism \(\phi\) has all prescribed projected values and degree \(\mu<11(420-11)\). The pencil was arbitrary among general choices. We now reduce the first-plane degree of the morphism to one.

## 4. The projected graph

Let \(M=\phi^*\mathcal O(1)\). Write \(m\le10\) for the least twist into which \(M\) embeds, meaning \(M\hookrightarrow\mathcal O_A(mH)\). By §5 of the trace and plane bounds,
\[
                     1\le m,\qquad m(420-m)\le\mu\le420m .
\]
The proof of (5) of §6 there applies to this pencil, giving
\[
                         h^0(kH-M)=T_{k-m},\qquad k=417-m .
\]
For clarity the required general divisor of the pencil is transitive over the field of its parameter because it is the fibre of a morphism from an integral curve. A minimal degree-\(m\) form through this divisor is irreducible over that field by transitivity. A degree-\(k\) form through it must be a multiple by Bézout, since \(km<\mu\), giving the identity.

The integer \(m\) is the same on the independent generic slice, by base change exchanging the two parameters. Suppose \(2\le m\le10\). The equation of the projected graph has bidegree \((m,1)\) after substituting the pencil \(z\). As before use all equations of that bidegree from the independent slice, so no field-of-definition issue for this one arises. If one has full support, transfer \(h=\lfloor440/m\rfloor\) powers of the same pencil on \(B\) to the first side of the weighted pairing. The \(h+1\) monomials now restrict along the graph to powers of the free pencil defining \(\phi\). The consecutive \(h\) relations generate the multiplication kernel and identify it with \(\mathcal O_A(kH-M)^{\oplus h}\), by local division wherever one of the pencil sections is nonzero. Thus the product rank on \(A\) before evaluating is \((h+1)T_k-hT_{k-m}\). Its restriction to \(E\) points loses at most \(f(420k+h\mu-E)\). As in the graph proof of the cited notes, changing frames in the projected coordinates rescales whole evaluation rows and leaves the rank unchanged.

The two ranks therefore exceed \(E\) by at least
\[
     (h+1)T_k-hT_{k-m}+T_{416-h}-E
              -f(420(k+hm)-E)-f(420(416-h)-E).
\]
The minimum over the nine integers and both endpoints, rounded down, is 8426 by the exact check in `interval-controls.js`. Concavity in \(E\) gives a contradiction. Propagation of the projected graph equation would force a single pencil value on the generic second-plane fibre, also impossible. Hence \(m=1\).

## 5. Recovering a plane projectivity

Take general homogeneous coordinates \(x,y,z_0\) in the second plane. The three projections \(x/z_0,\ y/z_0,\ (x+y)/z_0\) can all be taken general for the preceding argument since each map from frames to pencils is dominant. On the marked pairs they are ratios \(L/M_0,\ P/Q_0,\ R/S_0\) of independent linear forms on the first plane. Clearing denominators gives
\[
                      (LQ_0+P M_0) S_0=R M_0 Q_0 .
\]
It holds identically since it is a plane cubic identity at more than \(3\cdot420\) distinct points of \(A\). A possible common zero of a representing pair of linear forms is harmless. The homogeneous graph equations hold there as well, or one may discard at most three such points for the cubic proof.

If \(M_0,Q_0\) are not proportional, the numerator \(LQ_0+P M_0\) is coprime to both. This would require a quadratic divisor of a nonzero linear form. Thus the denominators agree up to scalar. The three resulting linear coordinates are independent since a line cannot contain so many points of \(B\). This gives a projectivity matching every pair. Indeed one can take \(z_0\ne0\) at all the marked \(B\)-points. If the common denominator vanished at any marked \(A\)-point, both numerator forms would vanish there by the homogeneous graph equations, impossible by independence.

The projectivity must identify \(A\) with \(B\) since \(E>420^2\). Isomorphisms between two fixed curves of genus greater than one form a finite set over the constants. Thus the matched target pairs are confined to a fixed graph, contradicting dominance on \(A\times B\). This proves the theorem. \(\square\)
