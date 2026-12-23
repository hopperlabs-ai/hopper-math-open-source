> HopperLabs Mathematics · Working paper, corrected edition. Written with AI systems. A second AI reader (Claude) read the corrections. Human readers are welcome. See [what changed](../notes-01.md#x24).

# Integral CM networks and weighted cuts

A cut with small crossing cost may place nearly all the mass on one side. The argument below must pay both for crossing edges and for correcting imbalance. We keep the weight normalization visible through the final sum because changing it can reverse the proposed network obstruction. A lower bound on a model network alone supplies no geometric construction.

## A weighted cut bound for degree four and a lower bound for CM contraction networks


**Revision note.** A separate AI reader found a transcription error in §5 of the first draft. At degree four with four degree-three neighbors the adjusted value is $1227/4000$, as in the saved output of the original calculation. The incorrect displayed value was $69/250$. The maximum, the theorem constants and the three programs of §§4 and 6 with their outputs are unchanged. A further program now compares every displayed entry of the three calculation tables with the computed values (§6). Revision 3 corrects the double-edge case of the contraction argument in §1 and states there the contraction model and the definition of $D(k)$. The bounds and the calculations are unchanged.

We prove two asymptotic bounds. Write $b=38701/120000<10/31$.

* Every loopless graph of maximum degree four on $N$ vertices has a bisection of size at most $bN+O(N/\log^2 N)$. Multiplicities count toward degrees. The two sides of a bisection differ in size by at most one.
* For the universal contraction cost $D(k)$ of balanced CM sign patterns, defined under Contraction networks in §1,
$$
             D(k)\ \ge\ \frac{158701}{38701}k-O(k/\log^2 k).
$$
In particular $D(k)>4.1k$ for all sufficiently large $k$. There is no explicit threshold here. The previous finite bounds and small exact values remain useful. This result counts vertices of contraction graphs. It gives no lower bound on an annihilator exponent, or on the complexity of constructing an algebraic cycle by other means.

For comparison, Serge Gaspers proves an $N/3+o(N)$ bound for both bisection width and cutwidth in maximum degree four in [Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster Exponential Algorithms, §§2.2 and 3.5](https://arxiv.org/pdf/2611.05146). Our conclusion here concerns a single nearly balanced cut. We use a nonbacktracking walk projected from the covering tree, control correlations at distance two and make simultaneous changes with a second Gaussian field. We make no priority claim.

## 1. A cut with bounded masses

The estimate we use is more specific. Let $H$ be a loopless multigraph on $N$ vertices with degrees 3 and 4. Assign weights $w_i\in[0,8]$ and let $n_d$ count its vertices of degree $d$. There are signs $\sigma_i$ with
$$
 C(\sigma)+\frac12\left|\sum_i w_i\sigma_i\right|
 \ \le\ \frac b2(n_3+2n_4)+O(N/\log^2 N),                         \qquad(\text{1})
$$
where $C$ counts edges with different endpoint signs. The error is uniform in the graph and masses. A loopless multigraph need not be connected.

## Bisections

Given a graph of maximum degree four, add two new vertices and pair unused half-edges to make the graph four-regular, allowing parallel edges. The number $D$ of unused half-edges including the eight new ones is even. Arrange them by vertex and pair the first half in order with the second half. A group has size at most four, hence at most $D/2$, so the new edges have distinct endpoints. Give the old vertices weight one and the new ones zero. In the random proof below $\mathbb E C\le b(N+2)+O(N/\log^2 N)$ and the expected absolute imbalance is $O(N^{3/4})$. Restrict to the original graph and move $\lfloor|\sum w_i\sigma_i|/2\rfloor$ vertices from the larger side. Each move adds at most four cut edges. Taking the expectation gives the stated bound. This argument uses the separate expectation estimates, since (1) alone has the smaller penalty $1/2$.

## Contraction networks

The model is as follows. Let $K$ be a finite Galois CM field with group $G$ and complex conjugation $c$. A sign function is a map $v:G\to\{1,-1\}$ with $v(cu)=-v(u)$. A list of sign functions is balanced if its values sum to zero at every $u\in G$. A four-factor input is a balanced list of four sign functions. Inputs may be combined by tensor product, which concatenates their lists, by reordering, and by contraction, which deletes two entries that are opposite sign functions. A balanced pair $(v,-v)$ may be used at no cost. The cost of a balanced list of $2k$ sign functions is the least number of four-factor inputs from which these operations produce it. Define $D(k)$ as the least number that suffices for every balanced list of $2k$ sign functions over every finite Galois CM field.

Record a construction as a multigraph. Each input is a vertex, each contraction is an edge between the vertices of the two deleted entries, a loop if both belong to one input, and each entry of the result is a terminal at its vertex. A vertex has valence four including terminals, or two if it is a free pair. Fix $u\in G$ and a set $A$ of vertices carrying $p$ terminals with value $1$ at $u$ and $q$ terminals with value $-1$. The values at $u$ of all ends at the vertices of $A$ sum to zero, and the two ends of an edge inside $A$ cancel. The ends in $A$ of the edges leaving $A$ therefore have values summing to $q-p$, so at least $|p-q|$ edges leave $A$.

Let $k\ge2$. Take $K$ with at least $\binom{2k}{k}/2$ conjugate pairs $\{u,cu\}$, for instance a sufficiently large cyclotomic field. Assign one member of each pair of opposite divisions of the $2k$ positions into $k$ positive and $k$ negative to a different conjugate pair, as the values at $u$, with the opposite values at $cu$, and give the remaining conjugate pairs any balanced values, again opposite at $u$ and $cu$. In the resulting balanced list no two entries are opposite, so no free pair carries two terminals, and for a set $A$ with $t$ terminals some $u$ gives $|p-q|=\min(t,2k-t)$. In every construction of this list at least $\min(t,2k-t)$ edges therefore leave each such $A$. Suppress the vertices of valence two as in the reduction below. This changes neither the number $n$ of vertices of valence four nor this inequality. Hence every construction of this list gives the following graph condition. Each of $n$ vertices has valence four including terminals, there are $2k$ terminals, and every cut must have at least $\min(t,2k-t)$ edges when one side contains $t$ terminals. Realizing every balanced pattern thus requires this condition, and the model permits fields large enough to realize all patterns. Consequently $D(k)$ is at least the least $n$ for which such a graph exists, and the bound is proved for that $n$. The converse, that such a graph serves every balanced list, is not used here.

The previous bounds mentioned at the start are stated in separate unpublished notes that are not reproduced here. They read $\max(2k-3,\,3k-16\sqrt k)\le D(k)\le\min(k(k-1)/2,\,6k)$ for $k\ge2$, with the values $0,1,3,5,8,11$ for $k=1,\ldots,6$. Nothing below depends on them, and their upper bounds need constructions, among them the converse, that this paper does not give.

For $k\ge4$ a smallest network is simple and connected. Terminal-free components can be omitted and any separate component holding a proper positive share of the terminals violates the cut condition. Remove loops and contract vertices connected by parallel edges, discarding the internal edges between them. The contraction retains the cut inequality by restricting to cuts that put the contracted vertices together. Removing a loop lowers the valence by two. Contracting two vertices of valence four joined by $m\ge2$ parallel edges gives $8-2m$ remaining ends, counting terminals. For $m=2$ the new vertex has valence four and is retained, and the network already has one vertex fewer. For $m=3$ or $4$ the new valence is two or zero. Suppress a valence-two vertex by joining the two ends, transferring a terminal to its neighbor if needed. Every cut afterwards extends with the same demand and crossing count before suppression. Two isolated terminals would violate the cut condition. Empty valence-zero vertices can be omitted. These reductions give simplicity by minimality.

A singleton has at most two terminals. Two vertices each with two terminals cannot be adjacent, since their cut would have at most two edges with demand four. Thus each such vertex has two distinct neighbors of internal degree three or four. Remove the two-terminal vertex and replace its two internal edges by one edge between the neighbors. Assign both terminals to one fixed endpoint of the new edge. For any sign assignment on the remaining vertices give the removed vertex the sign of that endpoint. This preserves the cut size exactly, and the assigned weights give the exact original terminal counts. A remaining vertex of internal degree $d$ receives weight at most $(4-d)+2d\le8$, so (1) applies.

If $n_2$ is the number removed, then $2n_2+n_3=2k$, $n=n_2+n_3+n_4$ and $n_3+2n_4=2(n-k)$. The original demand is $k-|\sum_i w_i\sigma_i|/2$. Equation (1) gives $k\le b(n-k)+O(k/\log^2 k)$, since the remaining size is of order $k$. Indeed the weights sum to $2k$ and are bounded by eight, and it suffices to consider $n<5k$. Rearranging proves the network bound.

## 2. The two required correlations

Take an integer $R\ge 3$ and put
$$
 e_j=\sqrt{\frac{2}{R+1}}\sin\frac{\pi j}{R+1}\quad(1\le j\le R),
 \qquad e_j=0\ \text{otherwise}.
$$
The squared norm of this sequence is one. Write $s_a=\sum_j e_j e_{j+a}$. Then $s_1=\cos(\pi/(R+1))$, using the sine addition formula with zero endpoints. Also $1-s_2\le4(1-s_1)$ by the triangle inequality for differences of shifts.

At vertex $i$ start a random walk choosing an incident edge uniformly, then at each subsequent step choosing uniformly among incident edges except the edge just traversed. A different parallel edge remains available. Put
$$
 v_i(y)=\left(\sum_{j=1}^R e_j^2\,\Pr_i(\text{endpoint after }j\text{ steps is }y)\right)^{1/2}.
$$
These are unit vectors supported within radius $R$. With independent standard real normals $Z_y$ take $X_i=\langle v_i,Z\rangle$.

Lift any specified edge or nonbacktracking path of length two to the universal covering tree of its component. Equivalently, unfold the graph by keeping distinct walks without immediate reversals separate along every branch. On the tree, use the corresponding vector rooted at each chosen lift. A projected coordinate is the Euclidean norm of the tree coordinates over its fibre, since the squared masses of all lifted walks to that endpoint add. By Cauchy–Schwarz, projection can only increase the inner product. This applies even when two distinct lifted neighbors have the same projection.

**One edge.** For degrees $p,q$ at adjacent roots, split the tree at their common edge. The branches going away from the other root give
$$
 \mathbb E X_i X_j\ \ge\ s_1\,a(p,q),\qquad
 a(p,q)=\frac{\sqrt{p-1}+\sqrt{q-1}}{\sqrt{pq}}.                    \qquad(\text{2})
$$
For example, at distance $l\ge1$ from the first root on its side, the first walk puts total probability $(p-1)/p$ there. For every such path the probability of reaching the same point from the second root at distance $l+1$ is the first probability times $p/[q(p-1)]$. The square-root overlap is thus $\sqrt{p-1}/\sqrt{pq}$ before multiplying by $e_l e_{l+1}$. There is no mass at distance zero.

**Two incident edges.** If the two outer degrees are $p,q$ and the center has degree $h$, then
$$
 \mathbb E X_i X_j\ \ge\
 s_2\frac{\sqrt{p-1}+\sqrt{q-1}}{\sqrt{pq(h-1)}}
        +\frac{h-2}{(h-1)\sqrt{pq}} .
                                                                    \qquad(\text{3})
$$
Indeed the two outer branches now require one extra choice at the center, with probability $1/(h-1)$. For equal distances $l\ge2$ on the other branches at the center, the square-root overlap is $(h-2)/((h-1)\sqrt{pq})$. At distance one the center itself contributes $1/\sqrt{pq}$ before the factor $e_1^2$, which is larger. Denote the right side at $s_2=1$ by $a_h(p,q)$. In (2) and (3) the loss relative to the limiting lower bounds is uniformly $O(R^{-2})$.

## 3. Changes controlled by a second field

Let $x_i=\operatorname{sign}X_i$ and take $y_i$ from an independent copy of the entire field. The probability that $x_i\ne x_j$ is $\arccos(\langle v_i,v_j\rangle)/\pi$, by rotational symmetry in the plane spanned by the two vectors. The same holds for $y$. The limiting upper bounds on the disagreement probability for an edge, and for neighbors of a center of degree three, are as follows, each with additive $O(R^{-2})$ error.

| Outer degrees | 3,3 | 3,4 | 4,4 |
|---|---:|---:|---:|
| Edge | .109 | .138 | $1/6$ |
| Two edges, center of degree three | .187 | .212 | .237 |

All decimals in the tables are rational upper bounds. The angle calculation uses (2) or (3) and monotonicity. Equality at $1/6$ uses $a(4,4)=\sqrt3/2$. The program `costs.py` of §4 certifies the other entries in rational arithmetic by bounding the cosine at the proposed angle from above. All limiting correlations used as arguments of this upper estimate lie strictly below one, independently of any actual correlations equal to one.

For $d_i=\deg i$ let $T_i$ count edges from $i$ to opposite signs. Define
$$
 M_i=\min(T_i,d_i-T_i),\qquad G_i=T_i-M_i=(2T_i-d_i)_+ .
$$
The value $M_i$ depends only on the signs of the neighbors. Call $i$ eligible when $G_i>0$. Simultaneously reverse every eligible sign for which $x_i=y_i$ to get $\sigma_i$.

Conditional on $x$, each eligible vertex changes with probability $1/2$. Relative to summing individual gains, an edge with both endpoints changed adds two to the cost if the old signs differed, and subtracts two if they agreed. For an opposite pair the probability of both changes, conditional on eligibility and $x$, is half the disagreement probability on that edge in the independent field, by symmetry. Drop the favorable correction on equal pairs. Charge half the expected penalty on each opposite pair back to each endpoint. It is at most $(1/12+O(R^{-2}))T_i$ per eligible vertex.

At degree three the eligible values $T_i=2,3$ give $T_i/G_i\le2$. At degree four the eligible values $3,4$ give $T_i/G_i\le3/2$. Consequently with $\lambda_3=1/3,\lambda_4=3/8$,
$$
 \mathbb E C(\sigma)\le
 \sum_i\big[(1/2-\lambda_{d_i})\mathbb E T_i+
                    \lambda_{d_i}\mathbb E M_i\big]+O(N/R^2).         \qquad(\text{4})
$$
In particular the interaction cost between changes has been included even in short cycles and across parallel edges.

## 4. Majority costs

For three neighbors the minimum incident cost equals half the number of disagreeing pairs among the three positions, including repeated neighbors. This is controlled by the second row of the preceding table.

For four neighbors, $M_i=(4-|\sum_l x_l|)/2$. Its expectation can only decrease if the entries of the Gaussian correlation matrix off the diagonal increase while the diagonal remains one. Here is a proof. Replace each sign by a smooth nondecreasing approximation and replace $|u|$ by $\sqrt{u^2+\epsilon^2}$. The mixed partials in different coordinates of this smoothed absolute value of a sum are nonnegative, by convexity and the chain rule. Interpolate linearly between the covariance matrices. For smooth bounded functions with bounded derivatives, differentiating the Gaussian density and integrating by parts twice gives
$$
 \frac{d}{dt}\mathbb E f(Z_t)
    =\tfrac12\sum_{l,m}(\Sigma_1-\Sigma_0)_{lm}
                               \mathbb E\,\partial_l\partial_m f(Z_t).
$$
Indeed the density derivative is the corresponding half-sum of its second spatial derivatives, as follows also from its Fourier transform. Use a common positive multiple of the identity added to both covariances and then take the limit for singular matrices. Finally remove the smoothing by dominated convergence. Each coordinate has a continuous marginal.

Use loadings $c_3=5/\sqrt{33}$ and $c_4=\sqrt{2/3}$. The three entries $a_4(p,q)$ in (3) are at least $c_p c_q$, by direct substitution. Compare with
$$
           c_p Z+\sqrt{1-c_p^2}\,Z_l
$$
at position $l$ of outer degree $p$, with a common standard normal $Z$ and independent standard normals $Z_l$ also independent of $Z$. At finite $R$ multiply all loadings by $\sqrt{s_2}$, so their pairwise products are at most (3). The change in the expected majority cost from using the limiting loadings is $O(R^{-2})$. Conditional on $Z=z$, each sign probability changes by at most $O(R^{-2})|z|$ since all loadings stay bounded away from one. Couple the four conditional signs by four independent uniforms and integrate.

For $z\ge0$, the probabilities of a positive sign for outer degrees three and four are respectively
$$
 P_3(z)=(1+\operatorname{erf}(5z/4))/2,\qquad
 P_4(z)=(1+\operatorname{erf}(z))/2 .
$$
Here $\operatorname{erf}(t)=2\pi^{-1/2}\int_0^t e^{-x^2}\,dx$. If $j$ neighbors have degree three, form the coefficients $q_l(z)$ of $u^l$ in
$$
 (1-P_3+P_3 u)^j(1-P_4+P_4 u)^{4-j}.
$$
By sign symmetry the expected cost is
$$
 \int_0^\infty (q_1+2q_2+q_3)\sqrt{2/\pi}\,e^{-z^2/2}\,dz .
$$
The following table shows two independent rational upper estimates and the coarser constants used in (4). Entries of the first two rows are rounded upward.

| Degree-three neighbors $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Decreasing sum | .637486490 | .613473555 | .588665863 | .563138079 | .536976439 |
| Polynomial integration | .637364769 | .613351834 | .588544142 | .563016358 | .536854717 |
| Bound used | .6378 | .6140 | .5900 | .5640 | .5380 |

**First check.** On the half-line the conditional cost is decreasing in each positive-sign probability when all four are at least $1/2$. Its derivative in one probability is one minus twice the probability of a positive majority among the other three. This is nonpositive by coupling with fair coins. The density is decreasing as well. The program `costs.py` uses the left endpoints of 12,288 intervals of length $1/4096$ up to three. The total remaining conditional cost is bounded by its value at three times a probability at most one. The script bounds each probability from below using the integrated degree-79 Taylor polynomial of $\exp(-u)$ at $u=x^2$, and the density from above with degree 36 at $u=z^2/2$. Individual terms are rounded outwards. Machin's identity and the alternating arctangent series enclose $\pi$. Its output is `costs.json`.

**Second check.** The program `integrate.py` expands the cost as $(5-\sum_{l<m}u_l u_m+\prod_l u_l)/4$, where $u_l=2P_l-1$ is the conditional sign mean at position $l$. This follows by checking the sixteen sign strings and taking independent expectations. The program integrates an upper polynomial of degree 616 exactly with rational coefficients on $[0,3]$, and bounds the tail by the conditional estimate at three. It uses the integrated odd truncation at 69 for the means and an even truncation at 30 for the density. The odd truncation of $\exp(-u)$ remains positive for $0\le u\le15$ by the Taylor error bound $15^{70}/70!<3^{-15}$. This ensures the lower means lie in $[0,1]$ and the same monotonicity argument applies. Its output is `integrate.json`.

## 5. Adding the costs and balancing the weights

At a vertex of degree $d$ with $j$ neighbors of degree three, bound $\mathbb E T_i$ by summing the edge row in §3, and use §4 for $\mathbb E M_i$. In (4) transfer $9/1000$ of the bound from the degree-three endpoint of each mixed edge to the degree-four endpoint. This adds $(9/1000)j$ for degree four and subtracts $(9/1000)(3-j)$ for degree three. The changes sum to zero. The resulting terms, with the uniform $O(R^{-2})$ omitted, are

| $d$ and $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 3 | $321/2000$ | $469/3000$ | $913/6000$ | $37/250$ | — |
| 4 | $38701/120000$ | $319/1000$ | $757/2400$ | $3733/12000$ | $1227/4000$ |

Each is at most $(d-2)b/2$. Hence $\mathbb E C(\sigma)\le b(n_3+2n_4)/2+O(N/R^2)$.

The final sign has mean zero since negating both fields negates the result. Its value is determined within radius $R+1$. At distance more than $2R+2$ the final signs are independent. The variance of $\sum_i w_i\sigma_i$ for weights bounded by any fixed constant is at most $O(N\,3^{2R+2})$ by counting vertices in a ball of maximum degree four. Take $R=\lfloor(\log_3 N)/4\rfloor$ for large $N$. The expected absolute imbalance is $O(N^{3/4})$, proving (1) by taking the expectation of the whole expression. This also proves the two separate estimates used for bisections.

## 6. Controls and reproduction

The program `local.py` checks both overlap formulas on six finite graphs, including repeated edges, mixed degrees, triangles and a bipartite graph. It checks the sign accounting on all 18,768 pairs of sign assignments in these examples. Ignoring interactions underestimates the cost in 3,720 cases. These controls test implementation details. The asymptotic assertion follows from the proof above. The output of the program is `local.json`.

The three programs and their saved outputs are in the folder `files`. Each uses only the Python standard library, takes no input and prints exactly its saved output.

A fourth program reads the three calculation tables of §§3, 4 and 5 from the text and compares all 30 displayed entries with the values that `costs.py` and `integrate.py` compute. It also checks the maximum $38701/120000$ and the ratio $158701/38701$. All entries agree. The comparison fails, as it should, when any one of the 30 entries is replaced by $99/100$ and when the earlier wrong value $69/250$ is put back. The program is not published.
