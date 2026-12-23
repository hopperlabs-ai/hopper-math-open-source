> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x30).

# Cutwidth for graphs of degrees four and five

A bisection controls one prefix. A layout must control all of them with a single ordering. Concatenating two layouts can add every edge crossing between the two pieces at an intermediate prefix. We examine how a degree bound pays for those edges during recursion, and keep the asymptotic error visible in comparing the two degrees.

## Two cutwidth bounds and their consequences


An ordering of an $N$-vertex graph controls the cuts after **every** prefix. For maximum degrees four and five we obtain the following upper bounds on the best such width. Parallel edges count toward degrees.

| Maximum degree | Exact upper coefficient $b_d$ | Cutwidth at most | Strict bound for sufficiently large $N$ |
|---|---|---|---|
| 4 | $965988994310928863/3000000000000000000$ | $0.321996332N+O(N/\log^2 N)$ | $0.322N$ |
| 5 | $121592003224948037/250000000000000000$ | $0.486368013N+O(N/\log^2 N)$ | $0.4864N$ |

The weighted argument supplies the local correlations and the reduction of the CM graph. The ordering proof gives one nested family of cuts, uniform control of the local estimates and concentration along the family. Its two separate numerical estimates already suffice for the last column. The comparison there with [Gaspers, Theorem 3.6](https://arxiv.org/pdf/2611.05146#page=22) concerns the coefficients of $N$. Edge-dependent estimates can be better for sparse inputs. For random regular graphs see the recoloring approach of Csóka, Fekete, Nagy and Szemerédi ([arXiv:2509.08531](https://arxiv.org/abs/2509.08531)). They add a recoloring phase to a local algorithm, improve the known upper bounds on the bisection width of random $d$-regular graphs for $d>4$, and deduce that random 5-regular graphs asymptotically almost surely have an internal partition. The proof here works with deterministic input graphs of every girth. We make no claim of priority.

## Combining the bounds

For a fixed degree $d$ and selection threshold $\tau$, equation (1) of the ordering proof gives the leading expression
$$
  (1/2-\lambda)dp+\lambda B_d .
$$
Here $p$ bounds the crossing probability of an edge before changes, $\lambda$ is the gain factor and $B_d$ is the expected minority count in the Gaussian comparison. First substitute upper bounds $P,M$ for $p,B_d$, since both multipliers are nonnegative. Then use the largest certified lower bound on $\lambda$, since $M<dP$. This order makes the direction of rounding explicit. Both calculations use the same parameters and the same comparison distribution. Combining their deterministic inequalities requires no independence.

For $d=4$ and $\tau=23/200$, the polynomial calculation supplies all three bounds. For $d=5$ and $\tau=8/25$, take $P=0.204832765$ and $\lambda\ge0.310761953$ there, and $M=0.941419141$ from the midpoint calculation. Substitution gives $b_5=0.486368012899792148$ as an exact upper coefficient. These are upper bounds on the construction, without any assertion of optimality.

## Consequences and limits

* In a sufficiently large simple 5-regular graph the middle cut has size $C\le b_5N+O(N/\log^2N)$. On each side the excess of internal edges over twice the vertex count is $(N/2-C)/2$. Pruning vertices of degree at most two preserves or increases that excess. Since the excess is at most half the remaining size, each core has size at least $N/2-C$. Minimizing crossings with these two cores fixed gives an internal partition with minimum internal degree three on both sides and **each side larger than $0.01363N$** for sufficiently large $N$. The leading size fraction before the error is $0.013631987100207852$. The existence of an internal partition is not new. Lin and Zeng ([arXiv:2610.19014](https://arxiv.org/abs/2610.19014), Theorem 1.2) prove it for every 5-regular graph on at least $10^7$ vertices. Bärnkopf, Nagy and Paulovics (A note on internal partitions: the 5-regular case and beyond, [Graphs and Combinatorics 40 (2024), article 36](https://doi.org/10.1007/s00373-024-02774-9); Proposition 2.4 and Theorem 2.6 in the numbering of [arXiv:2109.14421](https://arxiv.org/abs/2109.14421)) show that a simple 5-regular graph with a bisection of size at most $N/2+5$ has an internal partition, so existence also follows from the middle cut by their argument. Neither statement bounds the sizes of the two sides, but the proof of Proposition 2.4 does: each move takes one vertex across and lowers the cut by at least one, so from the middle cut there are at most $C$ moves and each side keeps at least $N/2-C$ vertices, as with pruning. The linear size thus rests on the middle cut lying below $N/2$ by a linear amount.
* For the universal four-valent balanced-sign contraction model of §6 of the ordering proof, $D(k)\ge(1+1/b_4)k-O(k/\log^2 k)$, hence $D(k)>4.1056k$ eventually. This is a bound on graph size within the specified construction. Algebraicity and the cost of arbitrary cycle constructions remain separate questions.
* No explicit threshold for sufficiently large inputs is obtained.

## Review and reproduction

An internal reader checked the earlier arguments on paper, called out the joint Gaussian hypothesis and the four-valent double-edge contraction case, and suggested combining the two degree-five estimates. This revision makes those points explicit. The corrected degree-four entry $1227/4000$ from the second weighted draft is retained. Its earlier transcription error did not change the maximum. The author reran the eight component calculations and checked the combined result using exact fractions. This is internal review of a mathematical argument with computational checks. External review and a formal proof remain open.

Combined checker · exact output · manifest

Run these commands from this directory with Python 3.11. Each component checks its own files. The combined checker also binds the full contents of both components to pinned digests.
