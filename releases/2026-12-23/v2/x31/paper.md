> HopperLabs Mathematics · AI-assisted working edition. See [status and open questions](../notes-21.md#x31).

# Catalytic complexity on the finite ladder

The apparent drop in the number of catalytic rows on a finite ladder depends on two issues. The allowed move list must stay fixed, and an upper bound at the next size must fall strictly below a lower bound at the preceding size. The first reported bounds allowed equality. We state exactly what they imply and record the later results that settle the case. The minimum is two, then four, then three at every later size.

## 1. The comparison

For endpoints A and B with equal reports and allowed replacements M, define κ to be the minimum number of rows in a multiset W such that $A+W$ can be joined to $B+W$ by replacements from M through nonnegative tables. The added rows need only be restored at the end. Enlarging M cannot increase κ, since every old walk is still legal.

The S09 record concerns a ladder with $4L+2$ vertices, $10L$ edges and a designated pair with $2^{L+1}$ rows each. Its basic rules consist of quadratic swaps and the specified frozen triangles. Two variants add degree-eight moves on complete four-vertex subgraphs or use all moves of degree at most four. The latter need not contain every move of the former. A lower bound under the larger rule list applies to a sublist. An upper bound moves the other way.

## 2. A proposed walk

The detailed report uses three auxiliary rows. In its block encoding these share the prefix consisting of the initial zero and $L+1$ zeros and have repeated triples 000, 110 and 010 respectively. For $L\ge3$ it proposes rearranging blocks by equal-tag swaps before each triangle. The schedule uses the exponent of two dividing each integer from 1 through $2^L-1$. The list for L = 3 is 0, 1, 0, 2, 0, 1, 0. The number of occurrences of j is $2^{L-1-j}$ for $0\le j<L$, by counting odd multiples of $2^j$. This verifies the schedule length. It leaves legality of each rearrangement and restoration of the three auxiliary rows to the block-transport argument. A complete argument for the same three rows is given in M014-B, Section 4, with its own order of the switches. It uses the triangle on $t,a_i,b_i$ exactly $2^{L-1-i}$ times, in agreement with the count above.

## 3. What the intervals imply

The S09 intervals for the basic rules were 2 at $L=1$, 3 to 4 at $L=2$ and 2 to 3 for $L\ge3$. They allow both 2, 3, 3, 3, … and 2, 4, 3, 3, …, and only the latter exhibits a fall. The values are now as follows.

| L | Lower | Upper | Basis |
|---------------|---------:|---------:|------------------------------------------------------------------------|
| 1 | 2 | 2 | M014-B, Theorem 1.1, and exhaustive search |
| 2 | 4 | 4 | M014-B, Theorem 1.1, and exhaustive search over three rows |
| 3 | 3 | 3 | M014-B, Theorem 1.1, exhaustive search over two rows and a walk of 33 steps |
| At least 4 | 3 | 3 | M014-B, Theorem 1.1, with explicit walks of 93 and 181 steps at sizes 4 and 5 |

The sequence begins 2, 4, 3, so the fall from size two to size three holds. M014-B, Theorem 1.1, gives a written proof for one copy of each endpoint, and its review is open. Its rule list allows a frozen switch on every triangle, so its lower bounds apply to the basic rules. Its walks switch only the triangles $t,a_i,b_i$, so its upper bounds apply as well. The lower bound four at size two uses a small finite enumeration over 5,984 projected loans, which a separate program repeats with the same counts.

The computations give the same values independently at the first three sizes. At size two no three-row loan works among all 179,481,600 multisets, and a four-row loan has a walk of 13 steps. At size three no two-row loan works among all 134,225,920 multisets. Both exclusions remain valid when the frozen moves on complete four-vertex subgraphs are added. They use reductions to single blocks and to classes of interchangeable rows, and no second program has repeated them in full. The recorded walks at sizes 3, 4 and 5 were replayed step by step with a separate program that checks nonnegativity, the reported counts, the legality of each move and both endpoints.

At size four the two-row search is incomplete. It stopped with 17 of its 32 remaining symmetry classes undecided, so by computation alone the value there is two or three. The lower bound three from size four onward rests on the proof in M014-B, Section 5.

The fall from four to three is also present when the frozen moves on complete four-vertex subgraphs are added. There it rests on the two exhaustive searches together with the walks above, which stay legal. It is absent when all moves of degree at most four are allowed. In that case M014-B, Theorem 1.1, gives zero borrowed rows at size one and one borrowed row at every later size.

## 4. Exact criterion for a decrease under the first bounds

Write $k_L$ for the minimum under the basic rules. Assume only the S09 intervals $k_1=2$, $3\le k_2\le4$ and $2\le k_L\le3$ for $L\ge3$. The sequence has a strict decrease at some consecutive pair if and only if either $k_2=4$ or $k_L=2$ for some $L\ge3$. Indeed the first alternative forces $k_3<k_2$. In the second, take the least such L. Its predecessor is at least three. If neither alternative holds, the sequence is exactly $2,3,3,\ldots$. The first alternative is the one that holds, since $k_2=4$. The second does not occur, since $k_L=3$ for every $L\ge3$.

For a fixed ladder, a finite certificate of infeasibility can be specified without assumptions about the search heuristic. Enumerate every multiset W of the proposed size from the allowed row alphabet. For each W exhibit a set containing $A+W$, excluding $B+W$ and closed under every legal replacement in both orientations. Induction on path length proves exclusion. Conversely the reachable component itself is such a set whenever the loan fails. The size is finite because moves preserve the total population and the alphabet is finite. With r possible rows and population N there are at most $\binom{N+r-1}{r-1}$ states by stars and bars.

Testing exactly three rows also excludes smaller successful loans when the rules permit adding idle rows. Append arbitrary rows to both endpoints and carry them unchanged along the same walk. This monotonicity needs the stated nonnegativity-only convention. Upper capacities or a ban on idle rows can destroy it. Under the basic convention the three-row exclusion at size two therefore also excludes loans of one or two rows there. Together with the four-row walk it gives $k_2=4$. The two exhaustive searches have no compact certificate of this kind that a reader could check without repeating them. The proof in M014-B, Section 5, does not depend on them.
