> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-21.md#x31).

# Catalytic complexity on the finite ladder

The apparent drop in the number of catalytic rows on a finite ladder depends on two issues. The allowed move list must stay fixed, and an upper bound at the next size must fall strictly below a lower bound at the preceding size. We identify the unresolved equality case in the reported experiment.

## 1. The comparison

For endpoints A and B with equal reports and allowed replacements M, define κ to be the minimum number of rows in a multiset W such that $A+W$ can be joined to $B+W$ by replacements from M through nonnegative tables. The added rows need only be restored at the end. Enlarging M cannot increase κ, since every old walk is still legal.

The S09 record concerns a ladder with $4L+2$ vertices, $10L$ edges and a designated pair with $2^{L+1}$ rows each. Its basic rules consist of quadratic swaps and the specified frozen triangles. Two variants add degree-eight moves on complete four-vertex subgraphs or use all moves of degree at most four. The latter need not contain every move of the former. A lower bound under the larger rule list applies to a sublist. An upper bound moves the other way.

## 2. A proposed walk

The detailed report uses three auxiliary rows. In its block encoding these share the prefix consisting of the initial zero and $L+1$ zeros and have repeated triples 000, 110 and 010 respectively. For $L\ge3$ it proposes rearranging blocks by equal-tag swaps before each triangle. The schedule uses the exponent of two dividing each integer from 1 through $2^L-1$. The list for L = 3 is 0, 1, 0, 2, 0, 1, 0. The number of occurrences of j is $2^{L-1-j}$ for $0\le j<L$, by counting odd multiples of $2^j$. This verifies the schedule length. It leaves legality of each rearrangement and restoration of the three auxiliary rows to the block-transport argument.

## 3. What the intervals imply

| L | Basic lower | Basic upper | Reported evidence |
|---|---:|---:|---|
| 1 | 2 | 2 | Small instance |
| 2 | 3 | 4 | Pair exclusion and four-row walk |
| At least 3 | 2 | 3 | Last-block obstruction and proposed uniform walk |

These intervals from S09 allow both 2, 3, 3, 3, … and 2, 4, 3, 3, …. Only the latter exhibits a fall. They exclude unbounded growth if the uniform construction checks out. They do not establish the strict fall quoted in the overview. Ruling out triples restricted to zero boundary coordinates does not eliminate arbitrary triples.

A decisive test would exhibit a two-row walk at some later size or exclude every three-row loan at size two and verify a later three-row walk. Canonicalize candidates only by symmetries of the endpoints and move list, then retain a path or a closed reachable set for each case. Publish the precise graph, row decoder, generators and solver certificates with that test. The detailed S09 account reports checks at sizes 3 through 8. This paper audits implications of the report and does not independently reproduce those walks.

## 4. Exact criterion for a decrease under the reported bounds

Write $k_L$ for the minimum under the basic rules. Assume the intervals in the table. The sequence has a strict decrease at some consecutive pair if and only if either $k_2=4$ or $k_L=2$ for some $L\ge3$. Indeed the first alternative forces $k_3<k_2$. In the second, take the least such L. Its predecessor is at least three. If neither alternative holds, the sequence is exactly $2,3,3,\ldots$. A single three-row loan at size two would therefore isolate the remaining question at all later sizes.

For a fixed ladder, a finite certificate of infeasibility can be specified without assumptions about the search heuristic. Enumerate every multiset W of the proposed size from the allowed row alphabet. For each W exhibit a set containing $A+W$, excluding $B+W$ and closed under every legal replacement in both orientations. Induction on path length proves exclusion. Conversely the reachable component itself is such a set whenever the loan fails. The size is finite because moves preserve the total population and the alphabet is finite. With r possible rows and population N there are at most $\binom{N+r-1}{r-1}$ states by stars and bars.

Testing exactly three rows also excludes smaller successful loans when the rules permit adding idle rows. Append arbitrary rows to both endpoints and carry them unchanged along the same walk. This monotonicity needs the stated nonnegativity-only convention. Upper capacities or a ban on idle rows can destroy it. Under the basic convention the missing task is therefore a complete three-row exclusion at size two or an explicit later two-row walk. The finite procedure alone supplies neither answer.
