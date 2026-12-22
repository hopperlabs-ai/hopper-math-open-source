> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-05.md#x01).

# Universal loans and shortest pivot walks

When is borrowed mass chosen? We compare a loan fixed after seeing the margins with one fixed from the dimensions alone. We then keep the pivot fixed and ask for a shortest walk. The distinctions matter even in principle. Translating an old fibre produces only those new tables above the loan entrywise. A proof starting by subtracting the loan from any new table therefore assumes exactly the containment it must justify. The enlarged-fibre argument routes from arbitrary new tables. A final counterexample separates peak displacement from the cost of a shortest walk.

## One fixed loan for each set of line sums

**Working candidate extension · December 21, 2026** · Pair-dependent proof and transfer lemma · Cycle lower bound · prior review record

Review K separated three meanings of a fixed loan. This note handles the middle question. prior reviews M and N support the routing argument with the clarifications below. A different rule in the whole enlarged fibre proof now covers previously inactive rows too. That step matters even if arbitrary rectangles are allowed. See the constructive tests for the five-row example. Both results are working proof candidates.

Minimum set of variable positions and exact costs goes further. It identifies the positions that must be allowed to vary even when a loan is placed freely, provided all enlarged tables must connect using p. It explains exactly why just keeping the original rows usable can fail.

## What is fixed?

Let F be the nonempty set of nonnegative integer m × n × 2 tables having one prescribed collection of line sums, with m,n ≥ 2. Each move adds an alternating unit rectangle to the first layer and subtracts it from the second. Write X for the first layer and H for the fixed sum of the two layers at each position. The second layer is H − X.

| Loan may depend on | Proposed conclusion |
|---|---|
| A pair of endpoints | At most min(m,n) − 2 units suffice by the earlier construction. |
| The line sums alone | The same sharp worst-case bound suffices for **all original endpoints in F with a single loan**. |
| Dimensions alone | For min(m,n) ≥ 3 no single loan of that size works for every line-sum choice. |

Here is the more precise claim for the middle row. Call a position variable if its first-layer value differs between two tables in F. Choose any column p with d > 0 variable positions. An active row belongs to a nontrivial component of the variable graph. Loan mass is the sum of W over all cells of both layers. There is one nonnegative integer loan W of mass at most m − d, supported in p, such that the translates A + W of all A in F lie in one connected component under nonnegative box moves using p. Intermediate states may use the loan. We make no assertion about other components of the entire enlarged fibre. The singleton case needs no loan.

## 1. An orientation for each current table

Build a bipartite graph of row and column vertices, including exactly the variable positions. The undirected graph depends only on the line sums. Given any current table X in F, direct a variable edge from its column to its row when X is positive there. Direct it from its row to its column when X is below H there. Both directions may occur.

Here and below ignore two opposite arcs of a single cell as a potential cycle. A cycle has at least four edges. Each nontrivial connected component is strongly connected in this orientation. To see this, fix a variable edge. Choose a table Y in F differing from X on that edge. Draw one arc per unit of decrease from column to row, and one per unit of increase from row to column. The resulting directed multigraph is balanced at every vertex by the common row and column sums. It splits into directed simple cycles. All arcs have the prescribed orientation. Each edge where X and Y differ is therefore on a directed cycle, with no opposing arcs on the same edge. Its endpoints are mutually reachable. Varying Y proves this for every variable edge.

In particular every variable column has at least two variable positions. In its own component it has both an outgoing unit and an incoming vacancy at every X. This last statement uses the existence of a cycle of actual changes, so the unit and vacancy can be on distinct rows.

## 2. Choose W before the endpoints

Fix the pivot p and consider the row vertices in each nontrivial component. At row i the pivot has X[i,p] tokens and H[i,p] − X[i,p] vacancies. Lending in the first layer adds one token. Lending in the second adds one vacancy. We need positive capacity at each active row and, per component, at least one token and one vacancy.

* In the component containing p, lend one vacancy at each zero-capacity pivot position. The unit and vacancy there already exist in every original table by §1.
* In every other component the positions in p are constant throughout F. First cover all its zero-capacity rows with a vacancy loan. Now test the component **after** these proposed loans. If it is empty, switch one of these units to the first layer, or add one token if no loan was proposed. Otherwise, if it is full, lend a vacancy at any row. The cases are exclusive. In the all-zero case the component has at least two rows, so switching one proposed unit still leaves a vacancy.

No row costs more than one unit. No variable position in p needs one. This gives the m − d bound. Every choice here can be made from F alone. With a fixed row order, use the first eligible row to resolve ties. The claim concerns existence and does not require that enumerating F be efficient.

## 3. Reduce to a single directed simple cycle

Given two members of F, decompose their difference into cycles as in §1. Apply the cycles one at a time towards the desired table. Every entry changes monotonically between its two allowed original values, so after each complete cycle the underlying table still lies in F.

For a nonpivot column j, the directed passage a → j → b increases X[a,j] by one and decreases X[b,j] by one. Realize it as a pivot rectangle by sending one pivot token from a to b. The two changes in j are allowed by the orientation. In p we require a token at a and a vacancy at b. The opposite changes in the second layer then hold automatically.

If a cycle contains p, cut it there. The remaining passages give a simple path of pivot transfers from a row with a token to one with a vacancy. The transfer lemma from the pair-dependent proof schedules the path. Its final loads satisfy capacity because the desired cycle was legal in F. If a cycle avoids p but its rows collectively have a token and a vacancy in the enlarged table, the same lemma schedules the cyclic list of transfers with unchanged final pivot loads. Each nonpivot column on a simple cycle is used once.

## 4. Reach a cycle whose pivot rows are empty

Assume every pivot position on the cycle’s rows is empty of tokens. The all-full case follows by interchanging the two layers and reversing the cycle orientation.

There is a directed path avoiding p from a row with a pivot token in this component to a vertex of the cycle. In a component away from p, use §1 and the token supplied by §2. In the component containing p, start with a simple directed path from p to the cycle. Its first arc reaches a row with an original pivot token. Drop that first arc.

The path from p establishes existence. To execute the walk, minimize length over **all** starting rows in this component that now have a token, including loans, and over **all** cycle vertices, removing p from the search. In the full case swap the two layers of the already enlarged table and reverse all orientations first. This includes the lent vacancies among the new token sources. Use the shortest approach in that graph. Every intervening row is empty in p, since otherwise the approach could start later. The approach is simple and its internal vertices are outside the cycle.

**First contact at a row.** Carry the token to that row by executing each successive two-edge passage. All receiving rows have a vacancy. Send it around the cycle and back to that row. Reverse the approach to restore every auxiliary change. The approach and the cycle share no column, so this reversal is legal.

**First contact at a column j.** Write the end of the approach as r → j, and the cycle through j as v → j → u. Carry the token to r using the complete passages of the approach. If there are none, r already has the token. Use r → j → u to enter the cycle. This places one extra first-layer unit at (r,j) and uses the cycle’s required decrease at (u,j). Carry the token around the remaining cycle from u to v. Use v → j → r to put the token back at r. The extra unit at (r,j) pays for this move, and (v,j) receives exactly its required increase. Row r has a vacancy because it previously sent the token. Reverse the earlier complete passages. Their columns are distinct from j and all other cycle columns.

In both cases the auxiliary changes cancel. The endpoint after this operation equals the intended next member of F plus the same W. Thus the construction can be repeated without changing W, including when successive cycles have different orientations.

## 5. Sharpness and a stronger requirement that fails

An active column has d ≥ 2. Transposing rows and columns if useful gives the bound min(m,n) − 2. Put s = min(m,n). Exchange identity and cyclic-shift layers on an s by s subtable and pad by zeroes. The difference has rank s − 1. Each supported rectangle has rank one and lies in a cycle space of dimension at most 1 + mass(W). A basis chosen among the rectangles must span that difference if there is a walk. This forces mass(W) ≥ s − 2. A single loan for the entire fibre must work on this particular pair.

Now fix a proposed loan before the line sums are known and assume s ≥ 3. If its mass is below s − 2, the same extremal pair defeats it. If it has mass s − 2, relabel and embed the cycle so that one loan unit lies on an already occupied position. The loan then adds at most s − 3 new support edges. The available cycle space has dimension at most s − 2, while the change between the two first layers has matrix rank s − 1. A basis of the available alternating rectangles would need at least s − 1 members. This contradiction proves the last row of the table.

## One loan can connect the whole enlarged fibre

**Working proof candidate · December 21, 2026** · Translated endpoints · Pair-dependent loans · Cycle obstruction · Evidence map · Executable tests

PC-M014 asks what happens when we add and return a loan. PC-M026 supplies the box moves. For two layers we can ask a stronger question. After adding a loan, are even the **new** tables with the enlarged totals connected? An original table plus the loan is only one kind of new table.

**Proposed answer.** Let F be a nonempty fibre of nonnegative integer m × n × 2 tables, m,n ≥ 2, with all line sums prescribed. Suppose column p has d > 0 positions that vary in F. A single nonnegative integer table W, chosen from the line sums alone, supported in p, of total mass at most m − d, makes **the entire fibre with the enlarged line sums connected by unit boxes using p**. If F is a singleton take W = 0. Choosing the better orientation gives the sharp worst-case budget min(m,n) − 2. This note also gives a reachability criterion and an exact distance formula for a single cycle.

These are written mathematical arguments with finite tests. Priority, formal proof and external review remain open. A reviewer of an earlier version does not automatically cover this stronger statement.

## 1. The graph at a single table

Write X for the first layer, H for the entrywise sum of the two layers, and H − X for the second. Line sums fix H and the row and column totals of X. Use distinct row and column vertices. Include i → j when X[i,j] < H[i,j] and j → i when X[i,j] > 0, with i a row and j a column. Both arcs may occur. In this note a cycle always means a **simple cycle of length at least four**. Going both ways across the same cell has zero effect.

A difference to another feasible first layer is a union of directed cycles, counted with multiplicity. Give each changed cell one arc per unit in its direction of change. Common margins balance every vertex. Following unused arcs decomposes this multigraph into simple cycles. There are no opposite arcs on one position in this difference. Executing whole cycles one unit at a time keeps each entry between its two endpoint values.

Two facts follow.

* A cell varies in F precisely when one of its available directions has a directed path back after deleting **both** arcs at that cell. A simple return path gives a legal unit cycle, and a differing table supplies such a cycle in the other direction. This detects variation from any one feasible table. A single interior cell with both arcs can still be fixed.
* Directed reachability is unchanged from table to table at these margins. Executing one unit cycle leaves its reverse available. Any old arc lost on this cycle can be replaced by going the rest of the way around its reverse. Apply the same argument backwards. This works also with selected rows held fixed, after removing those rows and using the remaining margins.

In the undirected graph consisting of the variable positions, each nontrivial connected component is strongly connected in the directed variable graph at every witness. Indeed every variable position belongs to a directed cycle of actual changes, all of whose positions vary. In particular a variable column has at least two variable positions and has a token and a vacancy on distinct rows at every original table.

## Faster variation test

The per-cell return-path test has a linear-time implementation after the graph is built. Compute the strongly connected components of the residual graph. Within each component form a simple undirected graph using **one edge per physical position**, even if both directed arcs occur. A cell varies precisely if its edge is internal to a component and is not an undirected bridge there. Here a bridge is an edge whose removal disconnects its endpoints.

A directed cycle of length at least four certifies both requirements. Conversely a one-way arc internal to a strongly connected component has a return path avoiding its cell. Consider an interior cell with arcs both ways between u and v. If deleting the cell leaves either endpoint able to reach the other, close that path with the corresponding reverse arc. Otherwise, inside the original component, every vertex can still reach at least one endpoint and be reached from at least one. For instance, take the prefix before the first use of the cell on a path to u, and the suffix after the last use on a path from u. The two surviving endpoints must agree, since u and v can no longer reach one another. The resulting two classes can have no remaining arc between them in either direction. Hence the removed edge was a bridge.

One component search and one undirected bridge search take time linear in vertices plus available positions. The computational appendix compares this test with enumeration, including fixed interior cells.

## 2. Exact reachability for a prescribed pivot

For this section take any fixed H and first layer X, including any loan already applied. A pivot token at i means X[i,p] > 0 and a vacancy means X[i,p] < H[i,p]. Delete all rows with H[i,p] = 0. In the remaining directed graph let S be the strongly connected component of p, the vertices reachable from p that can also reach p.

**Criterion.** For a table Y in the same fibre, X can reach Y by rectangles using p exactly when every position where X and Y differ has both its row and column in S.

Necessity follows because deleted rows can never participate. Each legal rectangle is a directed four-cycle through p. Its vertices are in S, and §1 shows S is unchanged by the move. Every touched cell therefore lies inside S.

For sufficiency take any unit simple cycle from the difference. Its vertices are in S. Use §3 to execute it, and repeat at the next feasible table. Section 1 preserves S. This gives a construction and a diagnostic for failure even when there is no loan.

## How this recovers the earlier PC-M026 pivot lemma

The private PC-M026 manuscript with digest 707bde859fcb already gives the path-order argument, the access route and the final-overlap correction in its ordering and prescribed-row lemmas (labels bx:order and bx:pivot, lines 126–150 and 726–800). These are sources for the construction. The earlier lemma assumes a feasible real matrix strictly inside **every** cell interval. It allows every pair along the other axis. After transposition and subtracting the lower bounds, the prescribed row becomes p, the pivot column.

To recover that case, let F be the strict real point in the translated intervals [0,H]. For any integral feasible X, direct the nonzero entries of F − X by sign with their positive absolute weights. The weighted graph is balanced. Every arc lies on a directed cycle. Indeed otherwise the vertices reachable from its head have a positive incoming weight with no outgoing weight. Thus every boundary position of X has mutually reachable endpoints. Every interior position already gives both directions. Strict feasibility makes all capacities positive and the whole row-column graph connected. Hence the pivot component in §2 contains every vertex. This derives the earlier connectivity conclusion and explains why thinking only about positive entries can miss cases with structural zeros.

The all-pairs assumption matters. PC-M026 gives a four-row example in which omitting even one pair isolates the starting state despite strict feasibility. I checked every omitted pair for widths 2 through 8, verifying the scaled strict point, the unique opening move and the component test in all 84 cases. With all pairs restored, independent enumeration and pivot search agreed on all 215 states across the 20 cases of widths 2 through 5. The present criterion uses the complete choice of row pairs after transposition.

**Formal boundary.** The archived Lean theorem Hopper.Split.relaxed_markov accepts nonnegative endpoints in three positive dimensions and permits a lower bound of −1 at every intermediate position. It does not require the same pivot in each step. Its source digest starts 6d6edad0f474 and the archived build log starts b229a891ad93. The prescribed-pivot distance, fixed loan and enlarged-fibre assertions here remain written candidates. See verification notes.

## 3. Route one cycle and count the fewest moves

Suppose the endpoint difference is one directed unit cycle C with k rows and k columns. A cycle row of zero pivot capacity makes the change impossible. Otherwise use the following rules. Each two-edge passage a → j → b with j ≠ p increases X[a,j], decreases X[b,j], decreases X[a,p] and increases X[b,p] by one. Its pivot effect is a transfer from a to b. A partially filled row can supply both a token and a vacancy. Both layers are legal exactly when the two nonpivot arcs are available and a has a token and b has a vacancy.

**C includes p.** Cut out p and its two incident edges. The remaining transfers form a directed path from a token to a vacancy. Use k − 1 moves.

**C avoids p and its rows have both a token and a vacancy.** Use k moves. In either case the columns used by those transfers are distinct, so ordering only affects pivot feasibility. At each internal row with zero tokens, require the incoming transfer before the outgoing one. At each full row reverse that order. A row with both resources imposes no order. These precedences are acyclic on a path. On a cycle a dependency loop would require every row empty or every row full. This includes k = 2, where opposite requirements on the same two transfers arise only in those uniform cases. Performing any currently eligible transfer respects the order, and each source in the remaining order is eligible. A cyclic rotation alone need not work. One move per changed nonpivot column is necessary, so both counts are optimal.

**C avoids p and all its pivot rows are empty.** In the graph with zero-capacity rows deleted, also remove p. Let ℓ be the shortest directed distance from **any** row with a pivot token to **any** vertex of C, measured in arcs. If C lies in S this is finite. Take a simple path from p to C and drop the first arc. Conversely any such approach gives access from p, and every empty cycle row has an arc back to p.

If ℓ is finite, a shortest approach has no interior token row and stops at first contact. Thus all receiving rows are empty and have positive capacity. The approach and cycle have only their terminal vertex in common.

* For a row contact with ℓ = 2h, carry a token along the h passages, around the k cycle passages and back along the reversed approach. The cost is k + 2h.
* For a column contact with ℓ = 2h + 1, first do the h complete passages. Write the last approach arc as r → j and the cycle passage there as v → j → u. Start with r → j → u, continue along the other k − 1 passages from u to v, and finish with v → j → r. This restores the extra unit at (r,j) and returns the token into the vacancy created at r. Undo the earlier approach. The cost is k + 2h + 1.

The earlier passages avoid all cycle columns, so their reversal is legal. Thus both routes take **k + ℓ** moves. When the cycle rows are full, swap layers, reverse the cycle and the residual graph, and exchange the two row roles in every emitted move.

**Why the detour cost is necessary.** Consider any successful walk in the empty case, up to and including the first move touching any cycle row or cycle column. Initially mark all token rows. On each move a → j → b, a was initially marked or has already received a token. If j is new, (a,j) has never changed, so a → j is available in the initial graph. Mark j from a. If b is new, (b,j) has never changed either, so mark b from j. Every marked vertex has a path from an initial token using the original arcs and only columns already touched. This argument uses no assumption about later directions of previously used cells.

If first contact uses a noncycle column, the new cycle row is reached by an even path of at most 2q arcs, where q is the number of distinct outside nonpivot columns used so far. If it uses a cycle column, the path to that column has at most 2q + 1 arcs, even if a cycle row is touched simultaneously. In this second case the sending row is outside C and its change in that column must be undone. The column therefore needs at least two moves. Each outside nonpivot column needs at least two moves to restore its entries, and every cycle column needs at least one move. A move uses exactly one nonpivot column. This proves at least k + ℓ moves in both cases and rules out a walk when no approach exists.

For row contact the approach uses h outside rows and h outside nonpivot columns. For column contact it uses h + 1 outside rows and h outside nonpivot columns. Thus each routed cycle costs at most min(2m − k, 2n − k − 1). No additivity or shortest-path claim is made for several cycles.

## 4. One loan for every enlarged table

Return to the original H. Give **every row** with H[i,p] = 0 one provisional vacancy in p, including rows having no original variable position. In every nontrivial component of the original variable graph, ensure a pivot token and a vacancy among its rows.

1. The component containing p already has both by §1.
2. In every other component, the pivot positions are constant across F. Evaluate the following alternatives **after** the provisional coverage. If there are no tokens, switch one proposed vacancy loan to a token. If none was proposed, add a token at any row of that component. If all original capacities there were zero, the component has at least two rows, so a vacancy remains.
3. Otherwise, if there is no vacancy after the initial coverage, add one. This case requires no zero-capacity rows in that component.

Resolve ties by the least row index. These choices are independent of the feasible witness. No row costs more than one unit, and the d variable positions in p are untouched. This proves the budget. A witness can also be obtained from the margins by an integral transportation flow with cell capacities H. The variation test uses at most two ordinary graph searches per cell. Outputting individual moves takes at least time proportional to their number.

**Repeated cycles.** A compact route can instead remove a simple cycle with multiplicity equal to the smallest remaining absolute difference on that cycle. Each such removal clears at least one differing position. For a cycle through p, only the sending and final rows change their pivot loads after each copy. They have enough tokens and vacancies for the entire multiplicity. A cycle avoiding p restores all pivot loads and all approach cells. Thus the same move block can be repeated that many times. At most mn blocks are required. This compressed route need not minimize distance.

Write W₁ and W₂ for the two nonnegative integer layers of the loan. All their entries outside p vanish. The total cost is the sum of W₁[i,p] + W₂[i,p] over the rows. Starting with X, the lifted first layer is L = X + W₁. The new capacity is H′ = H + W₁ + W₂. The second layer is H′ − L = H − X + W₂. Every row now has positive pivot capacity. Consider **any** directed simple cycle at L. A cycle through p belongs to the pivot component by definition. A cycle avoiding p uses unchanged columns, so it was also a legal cycle at the original witness. Its positions vary in the original fibre. That whole component is strongly connected by §1 and has a token row accessible from p and a vacancy row leading back to p. Thus the cycle belongs to the pivot component as well.

For any feasible enlarged target, its difference from L splits into just such cycles. The criterion in §2 connects L to it. Reversibility connects every pair of enlarged targets. This step is what extends the earlier result beyond translated endpoints. A choice of pivot or a transpose gives min(m,n) − 2. The exchanged identity and cyclic shift in the support and rank lower bound already force this much on one original pair, so the worst-case bound is sharp.

## Exactly which extra rows are necessary?

The simple rule above covers every row. When an earlier loan covering just active rows has already been chosen by the translated-endpoint construction, one can often leave more positions untouched. The following further argument concerns the **least additional mass with that earlier loan retained**, for moves using p. It does not minimize over all possible redesigns of W.

1. At one translated witness for the earlier loan, recompute which positions vary under the enlarged margins. Let R be the set of rows now variable somewhere but still of zero capacity at p.
2. Give each row in R one vacancy in p. Make no other additions.

Every such row is necessary. Two members of the first enlarged fibre differ on it. Adding any further loan to both keeps them feasible and different on this row. A pivot move cannot change that row if its pivot capacity is still zero. Thus at least |R| further units are necessary.

For sufficiency take the witness before this second loan. A newly variable row in R belongs to a simple directed cycle through p. A cycle avoiding p would already have made it variable in the original fibre. Consequently each newly added arc i → p can be replaced by an **old** directed path from i to p using only rows that already varied at this witness.

No previously fixed row can now become variable. Otherwise take a new directed simple cycle through it and replace the added arcs by the old paths just described. The resulting directed closed walk visits that row only once, between two distinct columns. Delete loops on the part joining those columns away from the row. This produces an old directed simple cycle through the row, a contradiction. All variable rows now have positive pivot capacity. Original variable components retain their paths and both resources. A directed cycle through p uses only these usable rows, and every cycle avoiding p is original. Hence §2 connects the whole final fibre after freezing the remaining zero-capacity rows.

This proof also explains the minimum dimensions of the earlier obstruction for d > 0. If the only original nontrivial component contains p, all added arcs of the old construction already have substitutes within that component. The same argument precludes newly variable rows. Failure therefore needs at least two original components and a further row. Each component has at least two rows and two columns. This forces m ≥ 5 and n ≥ 4, attained in §5.

This refinement is a written follow-up to the prior review. It uses its observation about minimum dimensions. On 3,120 binary group and pivot choices in size three the second loan was always empty, saving 1,152 units in aggregate compared with covering every row. On 120 examples with two four-cycles joined by up to four initially fixed rows, 56 needed a further loan. The rule added 186 units across all examples and avoided 480 unnecessary units. Independent state search reached every enlarged table. These totals count the same dimensions at different margins.

## If the loan can be redesigned

The minimum set of variable positions gives a stronger lower bound for the fifth row. Even a redesigned loan placed anywhere must cover that row when all moves use p. A separate placement with three vacancies gives eight connected tables and the same set of 13 variable cells as the ten-table example below. The cost can also depend on whether we allow any extra positions to vary.

## A prescribed pivot, including d = 0

When the pivot is fixed and every move must use it, the worst cost over nonempty fibres with d variable pivot positions is exactly m − d for n ≥ 3 and d ∈ {0,2,…,m}. With two columns the cost is always zero. The statement here permits W to depend on the margins. A universal loan chosen earlier has a different price.

The preceding construction still works when d = 0. There is no original variable component containing p, so use the constant-position rule for every nontrivial component. For a singleton take no loan. If n = 2, every simple cycle is a direct rectangle using p. Value d = 1 is impossible by the fixed column sum.

For sharpness with n ≥ 3 choose p and two other columns j and k. Set every capacity in j and k to one, permit capacity one at p just on the first d rows, and set all remaining capacities to zero. Prescribe first-layer row sums one. For d ≥ 2 take column totals 1 in p, 1 in j and m − 2 in k. For d = 0 take 0 in p, 1 in j and m − 1 in k. Every row can change. For d ≥ 2 each of the first d rows can take the unique pivot unit. Any of the remaining rows can exchange the j unit with another nonpivot row. For d = 0 the j unit can occupy any row. A row that must change cannot have zero enlarged pivot capacity because every allowed move uses p. The m − d missing capacities thus require m − d distinct units, even if one allows loans elsewhere.

I tested all 1,251 constant-pivot choices among the nontrivial binary 3 × 3 groups. Across them 2,592 translated states and 1,917 additional states were connected at their respective margins. I also checked all 27 sharpness examples for m from 2 through 7 and all possible d, with n = 3. The code below runs after the computational appendix.

## 5. Why the earlier construction alone is insufficient

Use the following five rows with pivot in the first column. Each string gives one row of H or X.

| Row | H | X |
|---|---|---|
| 1 | 1100 | 1000 |
| 2 | 1100 | 0100 |
| 3 | 0011 | 0001 |
| 4 | 0011 | 0010 |
| 5 | 0110 | 0100 |

The original fibre has four tables. The earlier rule lends a token at row 3 and a vacancy at row 4. Its translated tables are connected. A new table is obtained by moving first-layer units within rows 1, 5 and 4 from columns 1 to 2, 2 to 3 and 3 to 1 respectively. No pivot move can modify row 5, so this new table is inaccessible. Exhaustive search reaches six of seven enlarged tables. The stronger rule also lends a vacancy at row 5. Its cost is 3 = 5 − 2. Exhaustive search now reaches all ten tables of the resulting enlarged fibre. The two loans prescribe different enlarged line sums. Even if arbitrary rectangles are permitted, the first loan leaves row 5 frozen. No other row has positive capacity in both columns 2 and 3. The same two reachability counts hold with arbitrary rectangles.

**Scope of the distance result.** A unit cycle has a shortest route, but breaking a larger difference into cycles can lose optimality. One five-row test takes seven moves in one order, five when the cycle with empty pivot rows goes first, and four when the transfers in a repeated column are paired differently. The four moves attain the lower bound from the required nonpivot changes. See the explicit pairing and a candidate exact formula for interacting cycles. Review findings and corrections record which arguments have been checked.

## How much if only the dimensions are known?

**Working proof candidates · December 21, 2026** · When the margins are known · Three different quantifiers · Routing and replay code · Evidence map

earlier findings and corrections · Exact distance when cycles interact

One source of ambiguity in PC-M014 and PC-M026 is the order of choice. Here one nonnegative integer loan W is chosen **before any line sums or endpoints are given**. It can occupy either layer and any cells unless a support restriction is specified. All original fibres are nonempty and the tables have size m × n × 2 with m,n ≥ 2. Write s = min(m,n). Each move is a unit alternating rectangle in the first layer with the opposite change in the second. The first layer X has fixed margins and bounds 0 ≤ X ≤ H. A loan of mass b adds b units total to the two layers. All moves must keep both layers nonnegative.

The lower bounds below require only that original endpoints plus W be connected. The upper bounds connect the **entire enlarged fibre**, including the extra tables that the new margins allow. Thus the two versions have the same worst-case cost in each row.

| Moves allowed | Where W may be placed | Proposed exact universal mass |
|---|---|---:|
| Any rectangle | Anywhere | 0 for s = 2, otherwise max(s, 2s − 4) |
| Every rectangle uses a prescribed column p | Anywhere | 0 for n = 2, otherwise m + min(m,n) − 2 |
| Every rectangle uses p | Column p only | 0 for n = 2, otherwise 2m − 2 |
| Any rectangle | A prescribed column p only | 0 for s = 2, m for n = 3 and m ≥ 3, max(m, 2m − 4) for n ≥ 4 and m ≥ 3 |

For example, in a 5 × 4 × 2 table the earlier worst-case loan chosen from the margins costs two. A universal choice costs four with any rectangle. A specified pivot for every move raises this to seven. Requiring the loan itself to lie in that pivot raises the minimum to eight. Each number refers to a different condition.

## Why a feasible original table matters

The translation argument begins with an original table. Removing its existence hypothesis can change the answer. In a 4 × 4 array let the rows of H be 1100, 0110, 1010, 0001. Give layer one row totals (1,1,2,0) and column totals (1,1,1,1). Column four would need a unit in row four, which must be empty. The original fibre is empty.

Choose column four for the universal construction below. Give the first two rows a token there and the last two a vacancy. The enlarged row totals are (2,2,2,0) and column totals (1,1,1,3). The first three cells of column four are forced full and the last is forced empty. The first three rows and columns support exactly two matchings on a six-cycle. Neither can move. Thus the enlarged fibre is nonempty and disconnected even with all rectangles. The prior review and replay include this boundary example from S. It concerns this choice of loan outside the stated hypotheses.

## 1. Common routing facts

At any translated witness decompose the difference to an arbitrary enlarged target into unit simple cycles. Give an increasing position a row-to-column arc and a decreasing one a column-to-row arc, with repetitions for multiplicity. The difference is balanced. Each cycle has k ≥ 2 rows and k columns. Process whole cycles in any chosen order. At cycle boundaries every cell stays between its initial and final values, including when several cycles use the same position.

A passage a → j → b increases (a,j) and decreases (b,j). Using p to perform that passage sends a pivot token from a to b. If every cycle row has positive capacity in p, the following rules apply.

* For a cycle through p, cut it there and execute the remaining path from a row having a token to one with a vacancy.
* For a cycle avoiding p whose rows have at least one token and one vacancy in total, execute the cyclic transfers.
* For a cycle avoiding p with all pivot rows empty, an outside row r with a pivot token and an available vacancy at (r,j) for a cycle column j can supply it. Replace v → j → u by r → j → u at the beginning and v → j → r at the end. The other k − 1 passages go from u to v. This restores row r exactly and uses k + 1 moves.

For the first two rules order the transfers at empty rows incoming first and at full rows outgoing first. Partly filled rows impose no order. Execute any topological order of these constraints. On a path they can never form a cycle. On a closed sequence they could do so only if every row were empty or every row full. This includes two opposite transfers between the same two rows. Distinct nonpivot columns cannot interfere. See the routing proof for the details and the general distance formula.

## 2. Any rectangles, arbitrary placement

**Upper bound.** Transpose if needed so m = s. For m = 2 every difference cycle is a rectangle. Otherwise choose p and lend a positive capacity there at every row. Ensure at least one token and one vacancy among every three rows. For m = 3 use two token-only rows and one vacancy-only row. For m ≥ 4 take two token-only rows, two vacancy-only rows and both units at every remaining row. This costs max(m, 2m − 4).

First process all cycles avoiding p. For k = 2 use the direct rectangle on its two columns. For k ≥ 3 the triple condition gives both resources, and each complete cycle restores the pivot. Now process the cycles through p. Each completed path moves only the two pivot endpoints toward their targets. Every remaining endpoint change is still available because the decomposition has only one sign at each cell. The intermediate rows need only positive pivot capacity, which is fixed across the enlarged fibre. This reaches any target with the enlarged margins from a translated witness. Reversing that walk connects any two enlarged targets through the witness.

**Lower bound for s ≥ 4.** Suppose the proposed W has mass at most 2s − 5. Form the bipartite graph G of all row and column vertices, including isolates, and one edge wherever either layer of W is positive. There are at least m + n − (2s − 5) ≥ 5 connected components. We will choose a six-cycle on three rows and three columns. The original first layer is one matching around it, the second the other matching. Exchange them at the target. Throughout any walk the available support is contained in the union of G and this cycle, by the fixed two-layer sums.

**Case 1.** At least three components contain rows and at least three contain columns. Choose three distinct row components and three distinct column components with at most one in common. Here is an explicit justification. First choose as many row-only components as possible, up to three. If fewer are available, fill the row selection with mixed components. If any mixed components were needed, all unselected components contain columns, and at least two are unselected. Complete the column selection using at most one selected mixed component. If none were needed every column component is disjoint from the row selection.

Choose one vertex of the required type in each selected component. Arrange a six-cycle so that the two vertices belonging to the possible common component are adjacent. Contract each component of G and ignore loops. The six-cycle projects to a simple cycle of length six, or five in the common-component case. This is the entire graph of edges joining different components in the allowed support. No two of its edges are parallel. Two pairs with the same row component and the same column component would use the same two chosen vertices. Two pairs with their components interchanged would require two shared components.

Orient cell coordinates from row to column and represent changes by signed flows. Project an oriented edge to the same ordered pair of components, or to zero for a loop. Fix any cyclic orientation on the resulting cycle, including when it is odd. Incoming and outgoing signed flow still balance at a merged vertex by summing the original balances. Hence each projected circulation has the same signed coefficient on all edges in that cyclic orientation. A rectangle projects to at most four steps, so this coefficient is zero. The alternating matching difference traverses the original cycle once. Deleting a possible collapsed edge leaves one traversal of the whole projected cycle, a contradiction. Reusing a loan edge or repeating moves cannot change this linear obstruction.

**Case 2.** Fewer than three components contain rows. At least three other components are isolated columns. One layer of W has at most s − 3 units, so choose three rows with no units of that layer. Place the six-cycle on those rows and the three isolated columns. Before the first move touching any of these columns, the chosen layer on each selected row has zero total outside them. Such a move using only one of the selected columns must use two selected rows, and must draw a unit of this layer from outside the selected columns on one of these rows. This is impossible. A move using two selected columns would need a square within the bare six-cycle. The case of fewer than three column components is the transpose.

**Boundary s = 3.** Any two loan positions fit on a six-cycle. Pick three rows and columns containing them and choose a perfect matching of the 3 × 3 grid avoiding both positions. Of the six matchings, at most four meet either position. The complement is a six-cycle containing the support of W, with no available rectangle. Thus two units cannot suffice. This argument also covers a repeated position.

## 3. Every move uses a prescribed pivot p

When n = 2 every simple cycle already uses p and is a rectangle, so no loan is needed. Assume n ≥ 3.

**Lower bound for arbitrary placement.** W must give every row positive capacity at p. Otherwise exchange the two matching layers on that row and another row in two columns different from p. The uncovered row cannot change in a pivot move. This requires at least m units.

If at most one nonpivot column is untouched by W, there are at least n − 2 extra units outside p. Otherwise take two untouched nonpivot columns. If the mass were below 2m − 2, one layer would have at most m − 2 units. Two rows have none of that layer. Use the exchange on those rows and the two untouched columns. Until one of these columns is first touched, the total of this layer outside them remains zero on each chosen row. The first touch must use both rows, since no other row has any capacity in that column. The move needs a unit of the missing layer at p in one row, which is impossible. This proves a lower bound min(m + n − 2, 2m − 2). It also proves the 2m − 2 bound when W is supported only at p.

**First construction.** Put one token at the first row of p, one vacancy at the second, and both everywhere else in p. This costs 2m − 2. Requiring both colors somewhere in every pair of rows by itself can miss a row of capacity zero. This placement explicitly gives each row positive capacity. Apply the upper bound from §2 using the stronger condition of both resources on every pair of rows. This time use pivot transfers even for k = 2 away from p.

**Second construction.** Give row r one token at p, every other row one vacancy at p, and r one vacancy in each of n − 2 distinct nonpivot columns. This costs m + n − 2. Use the following order starting at a translated witness.

1. First take the cycles avoiding p whose pivot rows are all empty. None uses row r. Each cycle has at least two distinct nonpivot columns and hence touches a column j with the extra vacancy at (r,j). Use the split passage in §1. Each such cycle restores the helper row and every pivot load.
2. Take the other cycles avoiding p. They have both resources because a cycle has at least two rows, including some row other than r. Its vacancy at p is still available. A cycle using r might consume one of its nonpivot vacancies, which is why the first step comes earlier.
3. Finally take every cycle through p. Cutting each gives the path rule. Apply the precedence constraints even on this path. An internal row already full must send before it receives.

These two constructions attain m + min(m,n) − 2 when arbitrary loan support is allowed. The first construction attains the pivot-supported optimum for every m.

## 4. Any rectangle, but all loans in p

When s = 2 any cycle is already a rectangle. Assume m,n ≥ 3. Every row needs positive loan capacity at p. To see why, take a six-cycle through p using the uncovered row as the one row of the three that is not incident to p in this cycle. That row has only the two other columns available and no other row has both. A loan supported in p cannot create a rectangle touching the row. This forces mass at least m.

For n = 3 the m units can all be vacancies. Every cycle avoiding p then uses only two columns and is a direct rectangle. Every cycle through p is handled by the path rule. For n ≥ 4 put the six-cycle entirely away from p on any three rows. If the pivot entries on these rows lack one color, there is no first move. A row outside the three has capacity only at p, the nonpivot support contains no square, and a pivot move needs both colors on the selected rows. Each color must therefore be present on at least m − 2 rows. The bound max(m, 2m − 4) follows. The triple construction of §2 with the given p achieves it without transposing.

## Shortest pivot walks for several interacting cycles

**Working proof candidate · December 21, 2026** · One-cycle distances and reachability · Token scheduling lemma · An example where pairing matters · earlier findings and open questions

A move on a two-layer table uses the same prescribed column p throughout. The one-cycle problem counts an approach path. Several cycles can share such a path or avoid one by using a different pairing. This note asks for the shortest possible walk **over all decompositions, transfer pairings and legal orders**, with the pivot held fixed.

## Candidate formula

Let X and Y be the first layers of nonnegative integer m × n × 2 tables with the same line sums. Write H for the common sum of the two layers at each cell. Thus 0 ≤ X,Y ≤ H and both have the same row and column totals. Any previously chosen loan has already been included. A pivot move uses two distinct rows and p together with one other column, with unit alternating changes and opposite signs in the second layer.

A row with H[i,p] = 0 is frozen. If it differs, the distance is infinite. Otherwise omit all frozen rows from the following construction. Let **D** be the set of changed positions outside p. Define

    L = Σ over (i,j) in D of max(Y[i,j] − X[i,j], 0).

For a set Z of unchanged, positive-capacity positions outside p, build a directed graph using only the cells of D, the cells of Z and the pivot. At a permitted cell draw an arc from row to column if X is below H, and one from column to row if X is positive. Both directions may be available. Let **b** be the fewest positions in Z such that every row and column incident to D is in the strongly connected component of p. If no such set exists, put b = ∞. When D is empty take b = 0.

**Proposed exact distance = L + b.** There is a shortest walk on which every nonpivot position in D changes monotonically, and every used position in Z changes once in each direction. No other nonpivot position changes. This stronger statement explains why several cycles can share an approach.

The graph condition checks a proposed set of auxiliary positions by two ordinary searches. Minimizing the size of that set is a separate problem. The reference implementation tries subsets by increasing size. This note makes no polynomial-time claim for finding the minimum.

## 1. Necessity

Given any legal walk, let Z be all unchanged positions outside p that the walk actually touches. Freeze every other position outside D and p. A legal move is a directed four-cycle through p in this restricted graph. Reversing it preserves reachability. Indeed each arc that disappears can be replaced by the other three arcs of the reverse cycle, and the argument works backwards. Every touched position therefore has both vertices in the original pivot component. In particular Z qualifies.

Each move makes one increase outside p. Required increases contribute at least L. An unchanged position used at all needs at least one further increase to balance its decreases. Thus every walk costs at least L + |Z| ≥ L + b.

## 2. Separate the required transfers from optional positions

Fix any qualifying Z. For each required unit of increase outside p put one arc from its row to its column. For each required unit of decrease put one arc the other way. This directed multigraph on D has balanced columns. Its weak components are the components obtained on ignoring direction. Include each remaining isolated row as a component by itself and set aside columns with no required change.

At row i the initial number of pivot tokens is X[i,p] and the vacancies number H[i,p] − X[i,p]. The indegree minus the outdegree of its required arcs equals Y[i,p] − X[i,p]. Every component conserves the total at p. A component is **mixed** if it has a token and a vacancy, **empty** if all its pivot loads are zero and **full** if all equal capacity. Positive pivot capacity on the retained rows makes these cases exclusive. On an empty or full component every row must end at its initial pivot value. Its required arcs are therefore balanced at every vertex. Each nontrivial such component has a directed Euler tour starting at any chosen vertex.

A passage a → j → b increases the first layer at (a,j), decreases it at (b,j), and sends a token in p from a to b. The associated opposite changes occur in the second layer. On required cells every occurrence of one position has the same sign, so all orders respecting the pivot conditions are legal there.

## 3. Schedule the mixed components without extra cost

For a mixed component, balance its row imbalances by adding one arc per required unit of change in p, oriented by the same rule. Use a private copy of the pivot vertex for this component. If no arcs are added, omit this copy. The resulting nonempty graph is connected after ignoring directions, and balanced. Take a directed Euler tour and pair the incoming and outgoing arcs at each visit to a nonpivot column. This gives a list of required transfers without self-transfers. An isolated mixed row requires no transfers.

If the tour never meets p, the transfers form one connected row graph with both resources. If it does meet p, split it at every visit to p. Each part has a nonempty row walk from an initially occupied row to one with room. It cannot consist only of p → i → p, since changes at a position have only one sign. Thus each nontrivial weak component of the paired row graph has both resources. The final loads satisfy capacity by the target margins.

The transfer lemma now gives an ordering. For completeness, execute any currently legal transfer. If transfers remain at a stall, no arc exits the set of full rows, and final capacity then forbids an entering arc. No arc enters the empty rows from outside, and final nonnegativity forbids an exiting arc. A partially filled row cannot have a residual arc. Each residual weak component is consequently entirely empty or entirely full and has balanced degrees. Some earlier move touched it, since otherwise it would have been a pure component from the beginning. Immediately before the last such touch it had one token or one vacancy at the touched row. Insert an Euler tour there, in forward order for a token and reverse order for a vacancy, preserving each transfer’s direction. All loads return to their previous values, so the old suffix is still legal. The insertion removes a nonempty set of pending transfers. Repeat to finish.

Call all mixed components **active**. A row in an active component has a token at some time in this scheduled walk and a vacancy at some time, possibly at different instants. A touched row has this property because a transfer changes its load. An isolated mixed row always has both. Every active nonpivot column occurs in at least one scheduled passage.

## 4. Find where a new component can join

Call each unused column with no incident D edge a free column. A connector is one available directed arc in Z between two components, or two such arcs in succession via a free column. Its orientation must be one of the following.

* Active to empty
* Full to active
* Full to empty

Here active may include a previously used free column. Use the **initial** residual directions in Z.

While any nontrivial empty component remains, take a simple directed path from p to it in the qualifying graph. The first row has a token, so it is active or in a full component. Stop on first entering any still empty component, even an isolated empty row. The predecessor outside it is active or full, possibly with a single free column between them. The crossing must use Z, since cells in D cannot go between components. There cannot be two consecutive free columns in this bipartite graph. This gives a connector. When only nontrivial full components remain, use a path from such a component to p. Before the final arc into p there must be a row with room. Take the first transition from a full component to an active or empty one, ignoring a possible intervening free column.

Each connector uses fresh cells. A cell used for a previous connector has both vertices active, whereas a new connector has an inactive endpoint, or an entirely unused intermediate column. Its indicated direction is still available when inserted in the scheduled walk, since neither the existing walk nor its earlier insertions use these new cells.

**Inductive invariant.** The current schedule starts at X, realizes exactly the required changes in the active components, and never uses an inactive row or column. In D it uses only the sign of the required change, even if both residual arcs exist. Each selected auxiliary position has one increase and one decrease. Its first use must have an available direction in X. Using both directions in a reachability search never reserves the cell twice. Once selected, both its vertices are active. Splitting an old move retains its two original nonpivot changes with their original signs and preserves their order relative to all other changes at those positions. The only intervening changes are in the fresh component and connector.

## 5. Insert a tour, paying once for each new position

An empty component can execute its entire Euler tour starting at a row that has just received one token. That token moves along the tour and comes back. Every other row along it is empty at the instant it receives the token, even on repeated visits. For a full component use the vacancy in reverse order, keeping the original directions of transfers. At an isolated row the tour is empty.

**Active row a to a column j of an empty component.** At an instant when a has a token, use the directed Euler tour of the new component beginning and ending at j. Prepend a → j and append j → a. Group the resulting walk from a back to a into two-edge passages. The first creates the extra unit at (a,j) and the last cancels it. In between, a has room to receive the token back. The added cost beyond the required increases of this component is one.

**Active column j to an empty row b.** Choose any scheduled passage u → j → v. Replace it by u → j → b, the entire tour at b, then b → j → v. The first passage uses the available decrease at (b,j) and the last restores it. Both old rows are different from b. The original increase at (u,j) and decrease at (v,j) remain legal in the two halves, since the intervening tour is disjoint from the old component. This works even when the earlier passage itself used an auxiliary cell. Again the extra cost is one.

**Through a free column j from an active row to an empty row.** Transfer a token across j when the active row has one, make the new tour, then reverse that transfer. The two extra moves use two auxiliary cells. Column j becomes active and can later supply a passage to split.

**Full to active.** Exchange layers and reverse the connector and the signs of the required changes. This reduces to one of the preceding cases. Exchange layers back after insertion.

**Full to empty.** If the first vertex is a full row and the second an empty component’s column, use the first construction, inserting the full component’s vacancy tour immediately after its row sends the token. If the first vertex is a full component’s column, use the layer exchange. If the connector uses a free column, send the token from its full row to the empty row, execute both tours, then undo the transfer. These constructions need no earlier active vertex.

Each insertion leaves the old schedule intact outside the inserted portion or split passage. It executes every required occurrence of the new components. All touched optional cells return to their initial values. Every newly touched row now has both kinds of instants and every new column has a passage. Declare the new components and any used free column active. At least one previously inactive row joins at each step, even for an isolated bridge row. After finitely many steps all required changes have been made. The pivot values are then forced by the row sums.

The extra cost is exactly the number of distinct selected auxiliary positions used. For a minimum qualifying Z none can be omitted by §1, giving **L + b**. This argument also bounds the extra cost by the number of usable rows plus the number of nonpivot columns, since each connector takes at most one new cell per newly activated vertex.

## 6. Consequences and scope

* **No detour.** L moves suffice precisely when every nontrivial weak component of the changed nonpivot positions has a pivot token and a vacancy, with all its rows usable. Necessity follows because an L-step walk never touches an unchanged nonpivot cell. A pure component then cannot begin. Sufficiency is §3. This criterion is independent of any initial pairing of units in a column.
* **Scaling.** Multiply an original pair and both original layers by any positive integer q, then add the same fixed loan W to both endpoints. The test for a positive token or vacancy at a position is unchanged from q = 1. The support of D and the qualifying subsets are unchanged. Thus the distance is qL + b, with L measured before scaling. If a walk was impossible, it remains impossible. Explicitly, the available directions depend on positivity of qX + W₁ and q(H − X) + W₂, respectively. There is no cancellation. The same conclusion holds with no loan or if W itself scales by q. A bound on the simultaneous displacement of pivot entries is an additional constraint. The branch example and corrected peak calculation give a family where a cap of one costs max(0, k − q) extra moves at replication q for k branches. This is a two-layer pivot result. It does not settle the separate replication and diameter questions for four-cycle margins in PC-M046–047.
* **Costs by column.** If using nonpivot column j costs a nonnegative amount w[j], weight every required increase there by w[j] and minimize the total weight of Z, charging each selected cell its column’s weight. The necessity and insertion arguments count moves separately in each column and give the weighted version. The first code block tests unit costs. The second checks column prices separately.
* **Choice of loan for an L-step route.** If lending only at p is allowed, cover each zero-capacity row incident to D, then supply any missing color in each D component as in the earlier loan proof. Every such uncovered row needs a unit. A pure component whose rows initially all had positive capacity needs at least one extra unit somewhere in it. Where a zero row already required a loan, its color can provide the missing resource. An all-zero component has at least two rows. This achieves the least mass for an L-step route, optimizing over all possible pairings. A longer walk can have a different minimum loan.

## Peak displacement and its correction

V suggested imposing a cap on the displacement of the pivot, measured at a table Z by

    w(Z) = sum over i of max(Z[i,p] − X[i,p], 0).

Here X is the starting first layer. This is a limit on concurrent motion. A loan W in the other notes adds specified entries to **both endpoints**. Its mass places no such restriction on w. These are different problems. V’s example is useful, but its proposed peak of ⌈k/q⌉ overlooks an ordering. For q = 1, exit i can proceed once its own entry and the previous entry have supplied the necessary vacancy and token. Larger q allows direct steps to supply a token. I derived the correction below. The follow-up review X supports it. There is no formal checker credit.

## A family with an exact answer for both rules

Let k ≥ 2 and q ≥ 1 be integers. Take k main rows rᵢ and k pairs of branch rows aᵢ, bᵢ with cyclic indices from 0. There are k main columns cᵢ and two private columns dᵢ, eᵢ for every branch, plus the pivot p. All listed cells have capacity q. All others are zero. The two values in each position are the initial and target first-layer values. The second layer is always the complement within capacity.

| Column | First-layer changes |
|---|---|
| p | Each rᵢ stays at 0. Every aᵢ and bᵢ stays at q at the two endpoints. |
| cᵢ | rᵢ goes from 0 to q. rᵢ₊₁ goes from q to 0. aᵢ starts and ends at 0. |
| dᵢ | bᵢ goes from 0 to q. aᵢ goes from q to 0. |
| eᵢ | aᵢ goes from 0 to q. bᵢ goes from q to 0. |

A transfer u → v in j sends one pivot token from u to v and a first-layer unit from v to u in j. Write Iᵢ for aᵢ → rᵢ₊₁ in cᵢ and Oᵢ for rᵢ → aᵢ in cᵢ. After Iᵢ, perform q copies of bᵢ → aᵢ in dᵢ followed by aᵢ → bᵢ in eᵢ. This completes the entire branch and leaves the vacancy at aᵢ. A direct main step in cᵢ is rᵢ → rᵢ₊₁.

**Without a cap the distance is 3kq + k. A cap of two already attains it.** There are 3kq required nonpivot increases. Each branch begins full at p and must release a token in order to move. The only exit uses its extra cell (aᵢ,cᵢ), whose first-layer value must increase at least once and return to zero. This costs at least k additional increases.

* When q < k, do I₀, then q − 1 whole turns of direct main steps starting at r₁. For i = 1 through k − 1 do Iᵢ immediately followed by Oᵢ. Finish with O₀. Always include the branch work immediately after its entry. For i = 1 through k − 1, immediately after Iᵢ the old main token is at rᵢ and the new one at rᵢ₊₁. The two open branches are 0 and i, which need not be adjacent. Thus Oᵢ is already legal. After the last such exit the one remaining token is at r₀. Every main column gets q − 1 direct steps and one split step. The peak is two.
* When q ≥ k, for each i do Iᵢ, then k − 1 direct main steps from rᵢ₊₁ around to rᵢ, then Oᵢ. Add q − k whole turns just after the first branch is completed and before its direct steps. Now each main column again gets q − 1 direct steps and one split step. The peak is one.

**With a cap of one the distance is 3kq + k + max(0, k − q).** When q < k, take k − q branches first, using Iᵢ, their internal work and the exact reverse of Iᵢ. Each resets its main column. Use one full turn for each of the remaining q branches, as in the second construction. No main column exceeds its prescribed changes. A main step split between entry and exit is counted as one full step in this last sentence.

To prove the extra cost is necessary, decompose any cap-one walk into intervals from w = 0 back to 0 with w = 1 between. At zero all branch pivot rows are full and all main pivot rows empty, so only an entry can begin. During the interval one token is on the main cycle and one vacancy stays within the entering branch. No nonpivot column joins two different branches. A second entry is impossible and a return can only be to that same branch. Every branch needs at least one interval. Write N ≥ k for their total.

At the ends of each interval every cell (aᵢ,cᵢ) is back at zero. Indeed the only crossing changes in the interval are an entry and exit at that same cell. Each main row has unchanged total and an empty pivot at both ends. Each main column has unchanged total on the main rows. So across this interval the diagonal values (rᵢ,cᵢ) all change by a **common signed integer h** around the cycle. Summed over intervals, h totals q. The entry cannot increase a main diagonal, the return increases at most one, and every direct main move increases at most one. Thus the number of direct moves is at least max(0, kh − 1) ≥ (k − 1)h, even for backwards or zero progress. Add two crossing moves per interval and at least 2kq private-column moves overall. This gives at least

    2N + (k − 1)q + 2kq ≥ 3kq + 2k − q.

Taking the larger of this lower bound and 3kq + k gives 3kq + k + max(0, k − q). It follows that the smallest peak along shortest routes in this family is two when q < k and one otherwise. At k = 4, q = 1, V’s proposed peak was four. A shortest walk has 16 moves with peak two. A cap of one takes 19 moves.

## Checks of the two late review examples

The first function independently enumerates the original and enlarged tables in the infeasible-margin example and calls the unrestricted move search above. The original list is empty. Both enlarged tables are isolated. The second function constructs and replays both branch schedules for k = 2 through 10 and q = 1 through k + 2, checking 144 walks and 16,953 moves. An independent search of legal transfers under each cap confirmed the two minima below.

| k | q | Cap 1 | Cap 2 |
|---:|---:|---:|---:|
| 2 | 1 | 9 | 8 |
| 2 | 2 | 14 | 14 |
| 3 | 1 | 14 | 12 |
| 3 | 2 | 22 | 21 |
| 3 | 3 | 30 | 30 |
| 4 | 1 | 19 | 16 |

The searches in the accompanying project record use the same legal move definition as replay. They consider all valid orders, repetitions and reverse steps.
