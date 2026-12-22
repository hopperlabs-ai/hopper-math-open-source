> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-24.md#survey).

# What survives a change of representation?

*An evolving survey of the Hopper Math working papers*

**Abstract.** A table can be replaced by a vector of counts, a cycle by a lattice class, a field by a few observables and a proof by a list of checked declarations. Each replacement preserves some questions and destroys others. We give a test for deciding which conclusions descend to the replacement, then apply it to movement between tables, reconstruction from partial readings, integral cycles, spectral estimates and proof verification. The examples also show how to use a failed transfer to design the next experiment. The final catalogue links every manuscript in the collection. Its unit is a reading copy. Several copies examine the same mathematical result.

## 1. Which question was preserved?

Let $p:X\to Y$ record what we observe and let $f:X\to Z$ be the quantity we want. There is a function g on the image of p with $f=g\circ p$ exactly when f is constant on each fibre. Necessity follows by substitution. For sufficiency take any representative of a nonempty fibre and use its value. The hypothesis makes the choice irrelevant.

A useful quantitative version holds for real f with bounded oscillation on every fibre. On the fibre over y write a and b for the infimum and supremum of f. Any estimate v made from y has worst error at least $(b-a)/2$, since at least one of the distances to a and b is that large. The midpoint attains the bound, including when neither endpoint is attained. Taking the supremum over y gives the optimal unrestricted worst-case error. This argument says nothing about the cost of computing a midpoint or whether the midpoint itself is a feasible structured answer.

Now equip X with legal moves and require a path within a fibre. A constant report tests membership. A path needs information about intermediate states. We can ask for the least step size, shortest route, smallest amount of temporary slack, or fewest cells ever touched. The answers need not order proposed algorithms in the same way. These distinctions organize the first third of the collection.

## 2. Two tables, one report

Take four binary questions on the left and six on the right. Each of 24 cross pairs has four answer counts. A row is one of 1,024 binary words. The table is a multiset of rows, and the report is a linear image of its vector of multiplicities. The absolute number of rows is already known from any one pair.

In T26 the report forces a loss to vanish. The loss is nonnegative on every row and its total is a linear combination of reported counts. Only sixteen rows have zero loss. The reduced 96-by-16 matrix has rank fifteen. A real line of solutions remains. The integer and nonnegativity constraints leave exactly two tables with disjoint supports, each of size 26. Any path must move directly between them. Thus a report with very little ambiguity can require a large move.

Three conclusions deserve separate labels. The size of the fibre is two. Its least connecting move has size 26. The maximum over reports for this graph is at least 26. Only the third statement concerns a graph parameter. The earlier 24-row example concerns another report on the same graph. The two bounds combine by taking their maximum. Neither yields an upper bound. M031-032 contains the construction, T26 extracts it, and M033 addresses the other direction. They represent different reading tasks.

The planar examples in M014, M014-B and X31 change the question again by adjoining the same multiset of auxiliary rows at both ends. One can now visit new tables. With margins known, a choice that works simultaneously for many endpoints may be much cheaper than a choice made from dimensions alone. M026, M026-B, X01 and X02 distinguish when the loan is fixed, which tables it reaches, which positions may move and how much mass is displaced at once.

To see the logical trap, let $F_b=\{x\ge0:Ax=b\}$ in nonnegative integers. Translation by w identifies $F_b$ exactly with the subset of $F_{b+Aw}$ whose entries dominate w. Subtraction proves the assertion. For $A=(1,1)$ and $w=(1,0)$ the enlarged fibre includes $(0,b+1)$, outside that subset. A proof about translated endpoints must do extra work to cover arbitrary new endpoints. J01 and J02 propose a wider calculus for these distinctions.

## 3. Choosing better observations

The four-bit counting papers reverse the direction of the problem. Given a counting law, choose scales at which its values determine it. D16 studies a span, D17–D20 investigate periods and first disagreements, and D24–D26 examine boundary information and missing prescriptions. X03 asks whether adding a positive table translates every required scale onto the positive part of the next one. The same coordinatewise domination test appears here as for a loan.

Consider the eight scales 22, 28, 34, 46, 47, 53, 59 and 65 from X04. Conditional on the proposed six-coordinate decoder in the stated model, two different messages can agree at most five times. Their words differ at three or more coordinates. A single unknown error cannot put a received word within distance one of both. If the missing positions are known, any two can be erased. The proof separates the algebra of the inverse from the elementary distance argument. X05 asks whether terms can be removed from a particular dictionary. A new dictionary changes the optimization.

M030 and M040 study different forms of finite indistinguishability. In one, a long initial segment of a sampling curve can conceal a later difference. In the other, aggregates leave several lists consistent with a request. M054 and X32 restrict the language of the queries themselves. When comparing these results, specify the universe of inputs, the observations one may purchase and whether the object or only a statistic must be recovered. A decoder for one task can be overqualified for another.

## 4. Arithmetic, asymptotics and equality

Counting under dilation introduces three clocks. A first feasible lattice point, a denominator for the vertices and the least eventual period of a counting sequence answer different questions. M021, D05, X19, X20 and X35 give places to test this distinction. A generating function with a genuine pole at a primitive d-th root forces d to divide any eventual quasiperiod. Indeed, summing a polynomial separately on each residue class modulo p produces a denominator dividing a power of $1-z^p$. A cancelled factor gives no pole. The divisibility conclusion still requires an upper argument before it identifies a least period.

The union-closed sequence D12 through D28 studies common cutoffs, with special attention to transitivity, symmetry and near equality. D22 and D27 are essential context for the reorganized D28. An estimate for families satisfying a common rank condition cannot be silently extended to every union-closed family. X12 asks a structural question about equality. X13 tests how dependence changes the probability of a successful arithmetic choice. If N counts successes then

$$
\mathbb E N-\Pr(N>0)=\mathbb E\max(N-1,0).
$$

This elementary identity explains why a convincing first moment can miss the transition. The excess counts repeated successes on the same input. A similar issue appears in X14 and X15 when a power is selected after the random sample is known. Pointwise probability estimates need a simultaneous argument before selection. The analogy concerns quantifiers. It transfers no estimate between these settings.

## 5. When a lattice calculation meets geometry

G01–G58 investigate different ways to pass from classes and characters to cycles. There are several places to lose information. Rational span forgets integral index. Passing from a monoid to a group allows subtraction. A class can have a signed expression yet lack a positive representative of the proposed form. A generically finite map of degree d contributes d copies of the image in its pushforward, whereas the reduced image is counted once. These are independent operations.

A small model makes two losses explicit. The nonnegative combinations of 2 and 3 miss 1, although 1 lies in their group and twice 1 lies in the monoid. Thus neither group membership nor the existence of a multiple supplies an effective expression at the requested scale. The exceptional lattice papers M017–M019 and E8-A/B study related integral failures. They suggest a test for a cycle construction, without identifying their monoids with a geometric one.

Start with G01–G07 for the lattice and its index. Read G08–G18 with G31, G33, G34, G37 and G40 for character and support restrictions. Compare G19–G21 and X25 on the hypotheses needed to recognize a family. For positivity and multiplicities put G38, G39, G47 and G48 alongside X22 and X26. Then examine the projection restrictions in G54–G58 and X23. X24 puts a weighted cut inside a network model. Translating its lower bound back requires a proof that every proposed geometric construction yields an admissible network with the stated weights.

The paired papers J03–J06 pursue successive obstructions. A cycle in a complex may fail to be a boundary. A first-order solution may fail at second order, as $x=t$ for $x^2=0$ modulo $t^2$ demonstrates. X21 reports a four-copy object satisfying sixteen first-order tests in its specified algebra. Before invoking an earlier exclusion, compare the extension space and check which cross terms were allowed. Even complete agreement at first order leaves the lifting problem open. X21 now gives an exact simultaneous solution for four opposite-pair and four product parameters. J04 gives a complementary example on a different surface. Its first lift exists but the second obstruction equals 3/2. The contrast depends on the underlying geometry.

## 6. Uniformity is a mathematical obligation

The M053 series varies the observations, separation, dimension of a block and frequency of a mode. Suppose a bound at scale n is $C_m/n$ for each fixed m. With $C_m=m$, taking m equal to n removes decay entirely. A growing block therefore requires an estimate that tracks m. M053-G and M053-J offer concrete comparisons. M053-K raises a related issue for relative error. If a coefficient is exponentially small then a polynomially small absolute error can dominate it. Its proposed repair in §4.4 awaits an independent reading.

X07 and X08 separate a block calculation, a positivity statement and a continuum limit. X09 now encloses the analytic coefficients directly. The resulting 336 sign certificates settle the specified finite rectangle, with no extrapolation to the infinite criterion. X10 illustrates a gap between maxima on grids and a time integral of a continuum supremum. X11 separates a count of elements killed by two from the order of an entire group. The shared lesson is to name the missing implication. These studies leave the corresponding major open problems unresolved.

For X27–X29 the changing variable is the computational model. Quantification over orders in a restricted representation still leaves that representation fixed. X30 asks for a graph ordering controlling every prefix. Separate good cuts need not be nested. Again, a statement for each prefix individually is weaker than a single witness working for all prefixes.

## 7. What the collection can establish

A fresh check can shrink a claim. M001 separates the question, earlier approaching examples and the proposed matching lower bound. In M002-B the sign convention resolves the disputed negative residual. Direct Bessel calculations at two precisions explain the nearby apparent violations. The analytic proof must still cover the whole interval. M003 must retain the topology term for general surfaces. X33 shows why even a precise count of exported declarations requires a source comparison. X34 asks what the research tools achieved on the workloads actually measured.

This survey uses three tests for any proposed connection. Specify the map and its domain. State the question that survives the map. Give a witness for the reverse implication or exhibit the information it would have to recover. A surviving connection can justify merging proofs. A failed connection can justify keeping two closely related manuscripts separate.

The companion methods paper, FACTORY, turns these tests into a proposed research protocol. The catalogue that follows is generated from the private register. A new code adds an entry on regeneration. A change to a theorem, attribution or comparison still requires a reading of this text. An editorial hold remains visible until its stated objection is resolved.

## 8. What changed after the first reading

Three corrections illustrate different uses of a second pass. In M019 an invalid one-variable estimate is replaced by a weighted average. If $3c+2(u_i+u_j+u_h)=1$ with positive u terms, the weighted sum of $u_i,c+u_j,c+u_h$ with weights 4, 3, 3 is $2-u_j-u_h<2$. At least one distance increment is below one fifth. This repairs the local implication without changing its target.

D22 now includes a reproducible family on 84 points at cutoff 69. Its counts 2,293 and 2,341 differ by 48. D28 separates the elementary rank implication from the earlier estimates it needs. A finite example and a conditional bound play different roles here.

M014, M020-B, M026 and M029-C now include the successor manuscripts with worked examples. The independent tests cover a jump in hidden counts, a proper subsum after doubling, the first-move obstruction and three small determinants. The asymptotic theorems depend on arguments beyond these tests.

## Sources and responsibility

This AI-assisted synthesis draws on the manuscripts identified in the text and the Hopper Math review register. For the original graph question see Develin and Sullivant, [Markov bases of binary graph models](https://arxiv.org/abs/math/0308280), especially Conjecture 3.8 of version 1. Compare the [earlier 24-row example](https://math.hopperlabs.ai/results/k46/) with T26. The elementary arguments in this survey explain relationships. No priority determination or independent certification of the collection is offered.
