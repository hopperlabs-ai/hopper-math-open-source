> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-05.md#x02).

# Minimum active cells and exact lending costs

Fix the pivot and intersect the sets of positions that can vary under successful loans. The intersection supplies a necessary support. Attainment requires one construction that works simultaneously for every forced cell. We study that second step and the cost of attaining the support. Minimizing mass with the support unconstrained is a different optimization, since a cheap route may use extra vacancies.

## Which cells must a successful loan allow to change?

**Working mathematical candidates · December 21, 2026** · Whole enlarged fibre · Translated originals · Shortest routes · Review findings · 56-claim map

The five-row example in the earlier proof required an extra vacancy. Could a different placement avoid activating that fifth row? The answer here is **no when every move must use the chosen column**. More generally, the original margins determine a least set of positions that have to vary after lending. One loan attains the entire set simultaneously. If we agree to keep precisely that set, the least cost has a formula. Allowing extra positions to vary can lower the cost.

The arguments below concern two layers, nonempty original margins and a fixed pivot. They extend the earlier repair argument, which retained the earlier loan. They are written arguments with finite checks. No Lean, Nanoda, publication or priority claim follows from them.

The review record records earlier support for the least set M and the pivot-only price at M. The matching argument and the search over extra rows are later deductions with separate tests.

## Setup and result

Write X for the first layer and H − X for the second, with integral 0 ≤ X ≤ H. The original fibre consists of all tables with these bounds and the same first-layer row and column sums. A loan has nonnegative integer layers T and V. Its new bounds are H + T + V and its translated witness is X + T. Its mass is the sum of both loan layers. A move is an alternating unit rectangle using a specified column p, with opposite signs in the second layer. The move must stay within the bounds. At (i,p) a token means a first-layer unit and a vacancy means a second-layer unit. A loan succeeds when **all** tables at its new margins are connected, including any tables that are not translations of original ones.

A position varies if its value differs somewhere between two tables at the given margins. This is a property of the whole fibre. It does not presume connectivity under the allowed moves.

1. Let A be the rows containing an originally variable position.
2. For calculation only, give each row in A both one extra token T and one extra vacancy V at p. Compute the variable positions again. Let E be the resulting **nonpivot** variable positions and B their incident rows.
3. Put M = E together with (i,p) for every i in B.

**Claim 1.** Every successful loan, even with unrestricted placement, has every position of M variable. Some successful loan placed entirely at p has exactly M variable. Thus M is the least set under inclusion, and B is the least set of rows that must vary.

**Claim 2.** Among loans attaining exactly M, the minimum mass in p is z + a + b. When the loan may be placed anywhere it is z + a + b − ν. Here z counts the missing pivot capacities in B, a and b count two kinds of component that still need help, and ν counts how many such requirements can be paired. The definitions and proofs are below. Section 4 also gives an exact row-subset search when extra positions may vary and the loan is confined to p. In particular the cheapest way to keep the minimum number of positions variable need not be the cheapest way to achieve connectivity alone.

## 1. Why the set is forced

At X direct each cell from its row to its column when X is below H, and the other way when X is positive. It can have both arcs. A position is variable precisely when a directed simple cycle of length at least four contains it. In one direction apply the cycle. In the other direction take the signed difference to a table changing that position and decompose the balanced difference into cycles. A two-arc walk using one physical cell twice changes nothing. The reachability proof also shows how to compute this mask from strongly connected components and undirected bridges.

Two elementary observations make the argument work.

* If a position varies, its endpoints can reach each other using only arcs of variable positions at the given witness. Use the cycle containing it. This supplies a path for either orientation even if one arc is absent.
* A directed closed walk visiting a physical position just once certifies that the position varies. The rest is a return walk avoiding that position. Shorten it to a simple return path. A return by the same physical cell is excluded, so the cycle has length at least four.

Take an arbitrary successful loan. Each row i in A changes between two translated tables. A connecting path must use a move on i, and that move also changes (i,p). Thus (i,p) is variable. At the translated witness every original available arc is still available because both loan layers are nonnegative.

Suppose e in E were fixed under that loan. Take a directed simple cycle through e in the calculation of step 2. Whenever a virtual pivot direction on a row of A is absent at the actual witness, substitute a directed path of actual variable positions between its endpoints. All such paths avoid **both directions** of the physical cell e by the assumption that it is fixed. The initial simple cycle also traverses that physical cell only once. Other cells may be repeated or traversed in reverse. This gives a closed walk traversing e exactly once, a contradiction. Therefore every position in E varies. Now each row in B differs between two enlarged tables. Connectivity again forces its pivot cell to vary. This proves the lower inclusion M. In particular the deletion of a fixed bridge cannot invalidate this argument. None of the substituted paths uses fixed positions.

## Why the same construction can avoid every extra position

A row in A has a varying nonpivot position by its fixed row sum. Hence A ⊆ B. For i in A the virtual direction in either sense between i and p is available, and these pivot cells are variable. To see this last point, use a cycle of original changes through i. If it contains p, take the appropriate segment between i and p and close it with a pivot arc, or use the pivot edge already on the cycle. If it avoids p, a second row of the cycle also lies in A. Use a directed path on the cycle from the first row to the second, then the two pivot arcs to close it. For i in B outside A, a virtual simple cycle witnessing its variation has to use p. Otherwise it was already available originally. Thus i and p have paths both ways using virtual variable positions.

Consider a real loan adding entries only at pivot cells of B or at positions in E. Any new arc can be replaced by a path of virtual variable positions. For positions of E this follows directly from the first observation. For pivot cells it follows from the preceding paragraph. If a nonpivot cell outside E became variable, the same closed-walk argument, now replacing new arcs by virtual paths, would make that cell variable in step 2. This is impossible. A varying pivot cell outside B would force some other varying position in that row, also impossible. Consequently every such loan that succeeds has **exactly** M variable. For a quick example of attainment, give both a token and a vacancy at p to every row of B. Each is then mutually reachable with p. Every column of E is on a virtual directed cycle with rows of B, all retained. By the pivot criterion all enlarged tables connect. The next sections reduce the cost.

## 2. Cheapest loan in the pivot with exactly M variable

Use the directed graph K of E, with the orientations at X, retaining its incident vertices. No pivot edges occur in K. Collapse each strongly connected component. In the resulting acyclic graph a source has no incoming edge and a sink has no outgoing edge. An isolated component is both. Each source and each sink has a row. Indeed a nonpivot column in E has both incoming and outgoing arcs along a virtual simple cycle. Such a column cannot be a singleton source or sink. Each isolated component contains at least two rows because a column on a simple cycle has two distinct incident rows of E.

Count

* z, the number of rows i in B with H[i,p] = 0,
* a, the number of source components where every row has positive pivot capacity but every pivot load X[i,p] is zero,
* b, the number of sink components where every row has positive pivot capacity but every pivot load equals capacity.

Every successful loan must pay for those z rows. Each requires a variable pivot position. In a successful fibre whose variable positions are exactly M, each (i,p) for i in B varies. Its simple cycle supplies paths both ways between i and p using **only variable cells**, as in §1. Every column of E joins them by a cycle through one of its variable positions. This argument excludes paths through fixed bridges that plain reachability might otherwise use. When the loan is restricted to p, the nonpivot arcs on such paths are exactly among those of K. A source therefore needs a direct token arc from p. A sink needs a direct vacancy arc to p. Each of the a sources and b sinks requires an extra unit. These charges are disjoint because their rows have no missing capacity and a component with positive capacities cannot be both entirely empty and entirely full.

To attain the bound, fill each missing pivot capacity with a vacancy. In a source without a token, turn one such proposed vacancy into a token if possible. Otherwise buy a token on one row. Now give one vacancy to any sink still lacking one. A sink with a previously missing capacity cannot need this last purchase. It either retains a vacancy, or is also a source where a missing capacity was switched. In that case it has a second row and had no initial tokens, so a vacancy remains there. Break ties by the least row index.

After this placement p reaches all sources and all sinks reach p. Each component lies downstream of some source and upstream of some sink. All rows in B have positive pivot capacity. Deleting rows without such capacity therefore leaves all of K and p in one strongly connected component. By §1 no position outside M varies. The earlier pivot criterion connects every enlarged table to the witness. This proves both attainability and the exact cost z + a + b. If there were no originally variable positions, the construction is empty and the fibre is already a singleton.

## How this sharpens the earlier budget and repair

Let d be the number of originally variable positions at p. None of these d rows is charged in §2. For a counted source, the pivot load of each of its rows is zero. If such a pivot cell varied originally, a simple cycle through it would come from p to a token row and then reach this source through K. The token row would already belong to the source, a contradiction. Reverse this argument at a counted sink. The rows counted by z have no pivot capacity to begin with. Charging a distinct row for every unit gives

    z + a + b ≤ |B| − d ≤ m − d.

This includes a constant pivot with d = 0. For an original nonsingleton fibre, choosing a variable pivot in the better orientation recovers the earlier min(m,n) − 2 guarantee.

The lower inclusion for E in §1 used only connectivity of the translated originals. If that preliminary loan is placed in p on A alone, the reverse inclusion also holds because its available directions are contained in the virtual ones. Therefore its nonpivot variable positions are **exactly E**, even when some enlarged tables are stranded. The extra rows identified by the earlier repair are precisely those of B outside A still lacking pivot capacity. Any successful redesign must also cover these rows.

## 3. When one unit can do two jobs

Keep the requirement that exactly M vary, but allow loan entries anywhere. Form a bipartite graph on the a sources and b sinks just counted. Join a source to a sink if some arc of K goes **directly** from that source to that sink. A path through another component does not count. Let ν be the maximum matching size.

**Saving ν units is possible.** Each matched source already has a vacancy at p. Its matched sink already has a token there. For an arc between them, add the opposite direction at the same physical nonpivot position by lending one unit in the corresponding layer. The direction was absent, since otherwise they were one component. Now p can enter the sink and travel back to the source, and the sink can leave through the source. Omit the two extra pivot units for this pair. Each matched edge costs one unit instead of two. The initial payment for missing capacities is unchanged. As in §2 all vertices of K communicate with p, and §1 excludes any extra variable position. This construction costs z + a + b − ν.

**No further saving is possible.** In any successful loan with exactly M variable, select for each counted source one incoming arc along a path of variable positions from p. Select for each counted sink one outgoing arc along a path of variable positions to p. In each case choose an arc crossing the boundary of that component, using the original components of K. Every selected direction was absent originally. Each requires a paid unit on a particular cell and layer. None can be one of the z compulsory payments.

An arc can be selected by two requirements only when it leaves a counted sink and enters a counted source. Then it uses an edge of E, since it is on a variable path and does not meet p. The physical position originally had positive capacity and the opposite direction, giving precisely a permitted matching edge. Each requirement selected only one arc. Hence all twice-used payments form a matching, with at most ν pairs. The remaining requirements must be paid separately. This proves the lower bound even for loans that also add entries at fixed cells.

## 4. Three distinctions that affect the answer

All examples below use column one as p. Strings list rows. In each case X is the first layer and the second is H − X.

| Example | Rows of H | Rows of X |
|---|---|---|
| A fifth row is forced | 1100, 1100, 0011, 0011, 0110 | 1000, 0100, 0001, 0010, 0100 |
| An extra row can lower the price | 11100, 11100, 10011, 10011, 11010 | 01000, 00100, 00010, 00001, 00000 |
| One nonpivot cell can do two jobs | 11110, 11100, 10011, 10011 | 01000, 00100, 10010, 10001 |

* **Forced row.** In the first example A consists of the first four rows. B includes row five. The three missing pivot capacities therefore cost at least three units for every successful loan, with no restriction on its placement or on allowing more positions to vary. Three pivot vacancies suffice and give eight connected tables. The earlier construction used one token and two vacancies and gave ten. Both have the same 13 variable positions. The number of tables is a different measure. With the earlier two-unit loan plus one vacancy at row five, the formerly unreachable target in §5 of the whole-fibre proof is now only two moves away. Send a pivot token from row one to row five using column two, then from row five to row four using column three. The new pivot vacancy in row five is restored.
* **Extra row.** In the second example the two original blocks already have positive pivot capacity, all empty. With the minimum 12 variable positions, both blocks need a token and the cost is two. A single token on the unused fifth row at p gives access to both blocks through the vacancies on that row. All 12 enlarged tables connect but now 15 positions vary. Zero cannot work because the pivot is initially empty everywhere. A price of one is attainable when we allow more variation.
* **Two jobs.** The third example has one counted source and one counted sink. A pivot-only loan keeping precisely 13 positions variable costs two. Giving one token to row one, column four instead adds the missing reverse direction there. All ten enlarged tables connect while exactly 13 positions vary.

The two closed formulas concern a fixed pivot and the inclusion-least set M. They do not calculate the minimum if extra positions may vary and loans may be placed anywhere. A restriction on how many positions can vary also differs from a cap on how many units are out of place during a walk.

## Exact search if all lending stays at p but more cells may vary

For loans supported in p we can minimize mass even when extra positions are allowed. Enumerate row sets U with B ⊆ U ⊆ all rows. Temporarily supply both pivot directions on U. Let E(U) be the nonpivot positions now varying. Retain a candidate only if their incident rows are exactly U. For each retained set, apply §2 to E(U) and U, using **original** capacities and loads to compute the price. Take the smallest of these prices. The search examines at most 2^(m − |B|) row sets. This is an exact finite algorithm, without a claim of efficient optimization for large numbers of optional rows.

To see necessity, let a successful pivot loan have actual variable rows U. These include B. Every actual nonpivot variation is witnessed by a simple cycle, all of whose rows vary. That cycle is available under the virtual directions on U. Conversely, every actual pivot cell on U varies by connectivity. Replace any missing virtual direction by an actual variable path as in §1. Thus the actual nonpivot variation is exactly E(U). The §2 lower bound applies.

For sufficiency, use the §2 construction for a retained set. Its residual arcs are contained in those of the temporary calculation on U. No nonpivot position outside E(U) can vary, and every varying row lies in U. All vertices incident to E(U) communicate with p after unusable rows are deleted. Hence the constructed loan succeeds. In fact every position of E(U) varies. Each nonpivot column in E(U) has two distinct incident rows. With both rows joined to p, each of its edges is on an undirected rectangle in the pivot component. The bridge test in §1 rules out a fixed position there.

For a simple family, use three disjoint 2 × 2 blocks with unit capacities and one matching in each first layer. Give every row one vacant pivot cell. Add two empty rows with a vacancy in the first column of any chosen subset of blocks. Each such row costs one token to use and can reach all its chosen blocks. Any block that receives no such help needs its own token. Thus one may compare the four choices of helper rows by adding the number used to the number of blocks left uncovered. This is also a direct test of the general search.
