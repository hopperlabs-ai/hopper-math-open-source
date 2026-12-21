# Can exactly five people belong to a club?

**HopperLabs · 21 December 2026** · [Try four sets](https://math.hopperlabs.ai/observatory/four-sets) · [Offline figure and source](../../visualizations/four-sets/) · [Run the example](check.py) · [Declaration catalog](catalog.json)

Six people can join any of four clubs. Club A reports three members. Clubs B, C and D each report two. Every pair of clubs has exactly one person in common. How many people belong to at least one club?

## The missing fifth person

**Four or six. Five is impossible.** Each entry below describes one person's memberships. A dash means the person belongs to no club.

| Possible roster | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Six members across the clubs | ABCD | A | A | B | C | D |
| Four members across the clubs | BCD | — | — | AB | AC | AD |

In the first roster, one person accounts for every overlap. In the second, the BCD member accounts for three overlaps and the three people who joined A account for the rest. The totals agree. The rosters share no membership pattern.

Why can't we fill the gap? Five participating people would have nine memberships between them. After giving each person one, there are four extra memberships. Putting three extras on one person and one on another gives seven pair overlaps. Splitting them two and two gives six overlaps, but two three-club members must share at least two clubs, counting that pair twice. Every other split gives fewer than six overlaps.

[Two rosters](../../proofs/2026-12-19/v1/k3q/SurveyThreeLower.lean#L15-L25) · [Proof that these are the only possibilities up to reordering](../../proofs/2026-12-19/v1/k3q/SurveyThreeLower.lean#L70-L73)

## Four sets

A [report](../../proofs/2026-12-19/v1/k3q/SurveyWidth.lean#L373-L389) records eleven numbers in order. They are the population size n, the four named club sizes A, B, C, D, and the six pair overlaps AB, AC, AD, BC, BD, CD. Someone in three clubs contributes to all three corresponding overlaps.

A **missing size** is an impossible union size with a possible size on either side. The [criterion](../../proofs/2026-12-19/v1/k3q/SurveyWidth.lean#L510-L520) gives an exact test.

1. Every pair overlap must equal the same positive integer t.
2. Each club must have more than t members.
3. Compute S = A + B + C + D − 3t. It must satisfy 6 ≤ S ≤ n.

If and only if all three conditions hold, there is a missing size. It is **S − 1**. In our example S = 9 − 3 = 6, so 5 is missing. There can be [only one such hole](../../proofs/2026-12-19/v1/k3q/SurveyWidth.lean#L522-L526) in a four-set report. The [counting proof](../../proofs/2026-12-19/v1/k3q/SurveyWidth.lean#L796-L800) also checks uniqueness in its arithmetic representation.

| What is counted | Range | Number of distinct reports |
| --- | --- | --- |
| [Reports with an internal gap](../../proofs/2026-12-19/v1/k3q/SurveyWidth.lean#L840-L851) | n ≥ 5 | C(n, 5) − 1 |
| [Reports missing a specified internal size z](../../proofs/2026-12-19/v1/k3q/SurveyWidth.lean#L902-L913) | 5 ≤ z < n | C(z, 4) |

C(n, k) counts ways to choose k objects from n. Each distinct eleven-number report counts once. Reordering people leaves it unchanged. Exchanging two differently sized named clubs changes it. For n = 6 there are five reports with a gap, all missing size 5. The formulas count reports across all club sizes and overlaps, regardless of how many rosters produce each report.

## When six rows suffice

Think of each membership card as a row of yes or no answers. Only some pairs of questions may have published overlap counts. Draw an edge for each such pair. The [binary graph report](../../proofs/2026-12-19/v1/k3q/SurveyCoverGraph.lean#L11-L19) also fixes the number of cards and every individual yes count, even for an isolated question.

Suppose at most three questions touch every edge of this finite graph. Then any two tables with the same report can be connected by a sequence of changes that preserve the report, replacing **at most six rows at a time**. The number of steps may vary. [Move definition](../../proofs/2026-12-19/v1/k3q/SurveyCoverDegree.lean#L11-L20) · [CoverBound.upper](../../proofs/2026-12-19/v1/k3q/CoverBound.lean#L11-L16)

Choose one full answer pattern before planning the changes. We can choose a [path](../../proofs/2026-12-19/v1/k3q/SurveyCoverGraph.lean#L43-L51) on which its frequency changes by at most two per move. A different pattern may need a different path. In the sorted list of possible frequencies for that pattern, adjacent values differ by at most two. The same holds for the number of people answering yes at least once, since the all-no count is its complement.

[CoverBound.step_two](../../proofs/2026-12-19/v1/k3q/CoverBound.lean#L26-L30) · [Consecutive frequencies](../../proofs/2026-12-19/v1/k3q/SurveyCoverThree.lean#L32) · [Consecutive union sizes](../../proofs/2026-12-19/v1/k3q/SurveyCoverUnion.lean#L52-L58)

## When the bounds are sharp

Keep the three-question cover condition. Now also suppose the graph contains a [K₄ minor](../../proofs/2026-12-19/v1/k3q/SurveyCoverMinor.lean#L13-L25). This means we can find four disjoint, nonempty, connected groups of questions with an edge between every two groups.

| Quantity across all reports on this graph | Exact bound |
| --- | --- |
| Smallest row limit that always permits a connection | [6 rows per move](../../proofs/2026-12-19/v1/k3q/SurveyCoverSharp.lean#L22-L29) |
| Largest consecutive frequency gap for any one chosen pattern | [2](../../proofs/2026-12-19/v1/k3q/SurveyCoverSharp.lean#L31-L44) |
| Largest consecutive gap between possible union sizes | [2](../../proofs/2026-12-19/v1/k3q/SurveyCoverSharp.lean#L46-L55) |

These are worst cases. For a concrete graph, see [K(3,3) with an isolated seventh question](../../proofs/2026-12-19/v1/k3q/SurveyCoverK4Example.lean#L49-L54). The upper bounds above require only the cover condition.

## Complete bipartite reports

K(3,q) puts three questions on one side and q on the other. Each cross-pair reports [all four answer counts](../../proofs/2026-12-19/v1/k3q/SurveyBits.lean#L401-L405). For q > 0 and one chosen pattern, take any integer k between two feasible frequencies. Some table with the same report has frequency k or k + 1. Thus [adjacent feasible frequencies differ by at most two](../../proofs/2026-12-19/v1/k3q/SurveyThreeGap.lean#L42-L60).

For q ≥ 3, [every pattern has a witness](../../proofs/2026-12-19/v1/k3q/SurveyThreeGap.lean#L80-L99) with frequencies 0 and 2 only. The report can depend on the pattern. For the all-no pattern this yields [union sizes 4 and 6 only](../../proofs/2026-12-19/v1/k3q/SurveyThreeGap.lean#L101-L105).

To see how the clubs fit K(3,3), ask A, B, C on the left and A, B, D on the right. The reports for A against A and B against B prohibit mismatches. Each compatible row therefore comes from four answers. [The encoding](../../proofs/2026-12-19/v1/k3q/SurveyThreeLower.lean#L75-L91) pads further right-hand questions with zeros. The [two-table proof](../../proofs/2026-12-19/v1/k3q/SurveyThreeLower.lean#L195-L201) explains why changing all six rows at once can be necessary.

### One prescribed column

A separate [allocation lemma](../../proofs/2026-12-19/v1/k3q/SurveyThreeGapLiftSharp.lean#L95-L105) compares two distributions of n three-bit rows. In each, mark a subset for one right-hand question. The distributions agree in total and individual yes counts, and so do the marked subsets. Suppose the two overall 000 counts differ by at most one. An absolute difference d in the **unmarked** 000 counts is attainable for some such allocations exactly when 3d ≤ n + 1, for nonnegative integers n and d. This describes prescribed allocations. It does not say an edge report forces them.

## Two comparisons for K(4,6)

| Reproduce | What changes | What stays fixed |
| --- | --- | --- |
| [Search package](../../benchmarks/k46/) · [Code](../../benchmarks/k46/benchmark.mjs) · [Expected output](../../benchmarks/k46/baseline.json) | A balanced split evaluates 348 signatures, compared with 458 in input order and 30,240 exhaustively. | The eight groups, their sizes and the two solutions. Storage and timing require separate measurements. |
| [Proof comparison](../../benchmarks/k46/candidate.mjs) · [Original](../../proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean#L88-L98) | A direct use of the obstruction lemma reduces the proof body from 10 to 7 nonblank lines. | Same threshold statement. The metric measures source length alone. |

Both comparisons leave the published lower bound of 24 unchanged. The exact width remains open in the [release record](../../releases/2026-12-19/v1/results.json#L19-L23).

## Reproduce the checks

From the repository root, use Python 3.9+ and Node.js 22+ with their standard libraries.

```sh
python3 tools/verify.py
python3 research/2026-12-21/check.py
node --test benchmarks/k46/test.mjs
node benchmarks/k46/candidate.mjs
```

The [Python example](check.py) enumerates every unordered six-row table of four-bit answers, allowing duplicates. It groups them by report, compares observed gaps to the criterion, and checks all 36 cross-pair cells for the selected K(3,3) report. It also checks the catalog's declaration locations. General theorems require [replaying the formal sources](../../REPRODUCE.md#3-replay-the-formal-statements). The proof comparison prints both versions. Its header gives separate Lean replay instructions.

## Credit and scope

HopperLabs published the [proof sources](../../proofs/2026-12-19/v1/k3q/) on 19 December 2026 alongside [When pair counts force a large move](../../releases/2026-12-19/v1/k3q/paper.pdf). This guide indexes additional statements in those sources. The [original announcement](../../releases/2026-12-19/v1/results.json#L115-L155) focuses on the degree of K(3,q) and explicitly separates the gap results.

That record credits Develin and Sullivant with the six-row lower bound for graphs containing a K₄ minor. It also cites the earlier K(3,N) upper bound of 12 by Rauh and Sullivant and the K₄-minor-free result of Král’, Norine and Pangrác. See [the cited comparisons](../../releases/2026-12-19/v1/results.json#L142-L155).

AI tools assisted the release and this guide. The papers were awaiting peer review at publication. This companion adds no priority claim or independent certification. [Send a correction or earlier reference](../../CORRECTIONS.md) · [Reuse terms](../../LICENSE.md)
