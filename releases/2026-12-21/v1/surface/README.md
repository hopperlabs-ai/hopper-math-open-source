# Sharp density bounds for locally sparse surface maps

[Download the complete study](study.zip) · [Model and guide](https://math.hopperlabs.ai/results/surface/) · [Film](film.mp4) · [Verify the files](SHA256SUMS)

**Running this guide.** Unzip `study.zip` first. Local paths and commands below are relative to the `surface` folder in that archive. [Replay instructions](../../../../REPRODUCE.md) cover a full repository checkout.

**HopperLabs · Research preprint · 21 December 2026 UTC**
Combinatorics · Exact coefficient region and sharp bound · Checked in Lean 4 · No peer review claimed

[Read the paper](paper.pdf) · [Typesetting source](paper.tex) · [Interactive experiment](https://math.hopperlabs.ai/results/surface/) · [Finite checker](check.py) · [Formal proof](../../../../proofs/2026-12-21/v1/surface/Surface.lean)

## How many stops do two loops need?

Two circular transit routes each serve ten stops. They share one direct link, so the two endpoints of that link appear on both routes. A traveler riding both loops visits **18 distinct stops**. Now imagine they share two consecutive links. Three stops are counted twice and the total drops to **17**.

That one-stop difference matters when we limit how tightly loops can cluster. Suppose a transit authority requires every connected neighborhood of 17 or fewer stops to contain at most one loop. How many links can the entire system have?

Open [Where two loops meet](https://math.hopperlabs.ai/results/surface/) in a browser after downloading this directory. No server or network connection is needed. Choose **Two loops**, then **Shared path**. Count the white stops. Compare the polar sphere with the split dodecahedron. Drag the sphere, use the arrow keys, or play the 42-second guided tour. **Home** restores the initial viewing angle. The counts are also given below.

| Spherical map | Vertices | Edges | Faces | Fewest vertices supporting two connected cycles |
|---|---:|---:|---:|---:|
| Polar sphere | 140 | 170 | 32 | 18 |
| Dodecahedron with one extra stop on every edge | 50 | 60 | 12 | 17 |

A stop is a vertex. A direct link is an edge. A face is a region of the surface between links. The analogy ignores distances, directions, timetables and passenger demand. The theorem counts **every** cycle, including ones a transit agency might never designate as a route. Turning the drawing on screen changes none of the mathematical incidences.

## The bound

We consider finite, connected, simple graphs of minimum degree at least two, excluding a single cycle. Each graph is drawn on a closed surface so that every face is a disk with an even number of boundary sides, at least six. Write $n,m,f$ for the vertex, edge and face counts and $\chi=n-m+f$ for the Euler characteristic.

Call the local rule $H_k$ when every connected subgraph on at most $k$ vertices contains at most one cycle. Under $H_{17}$,

$$30m+40\chi\le 37n.$$

On a sphere, $\chi=2$. With 140 vertices this gives at most $(37\cdot 140-80)/30=170$ edges. The polar sphere attains that limit. The paper also constructs arbitrarily large examples whose edge-to-vertex ratios approach $37/30$. This second step rules out every smaller leading coefficient, even with a fixed additive allowance.

Under $H_{16}$ certain 17-vertex patterns can appear. Write $\Theta(a,b,c)$ for three paths between the same two endpoints that have no other vertices in common, with lengths $a,b,c$ in edges. Count each edge set once, allowing additional edges in the surrounding graph.

| Count | Pattern | Coefficient at the sharp endpoint |
|---|---|---:|
| $s$ | $\Theta(2,8,8)$ | $1$ |
| $t$ | $\Theta(2,6,10)$ | $5/6$ |
| $r$ | $\Theta(4,6,8)$ | $1/3$ |
| $q$ | $\Theta(4,4,10)$ | $0$ |

The bound becomes

$$30m+40\chi\le37n+s+5t/6+r/3.$$

In the second exhibit, each adjacent pair of faces makes three paths of lengths 2, 8 and 8. There are 30 such pairs. The left side equals 1,880 and the right side is $1,850+30$. Both maps reach equality for different reasons.

The paper determines exactly which real coefficients work throughout the family

$$(8\alpha-2)m+10\alpha\chi\le(10\alpha-3)n+A s+B t+C r+J q.$$

They must satisfy $\alpha\ge4$, $A\ge1$, $B\ge\max(0,3/2-\alpha/6)$, $C\ge\max(0,3-2\alpha/3)$ and $J\ge0$. These requirements suffice together, and even the bipartite sphere examples force them. The coefficient of $q$ may vanish. It cannot become negative, because suitable maps have quadratically many copies of that type in a graph of linearly growing size.

## What the proof does

1. Assign one unit to each vertex with two incident edges. Spread that unit over its long facial corners, counting the exceptions by adjacent decagons.
2. Use local sparsity to limit where short faces can meet. Only two patterns of length 14 need extra credit. The argument tracks transfers between neighboring faces and checks that no vertex pays more than its excess degree permits.
3. Sum the inequalities using Euler's formula and interpolate between three parameter values. Test the resulting restrictions against explicit spherical maps, growing families of paths and periodic examples.

The bound can flag a proposed map for closer inspection. A spherical map of this kind with 140 vertices and 171 edges must contain a connected part on at most 17 vertices with two cycles. The inequality alone does not find it. In general, satisfying the inequality does not guarantee local sparsity. A plane thrackle has further drawing constraints. The constructions here make no claim to realize such drawings or settle Conway's conjecture.

## Reproduce the checks

Run the following from this directory with Python 3.9 or later.

```sh
python3 -IB check.py
```

The script uses only the standard library. It constructs the four maps in Table 1 and twelve examples from the three families in Table 2, verifies the links and faces, enumerates short cycles and counts distinct theta copies. The final check searches weighted cycles through length 12 in the infinite periodic model with explicit tile offsets. The output includes 120 vertices, 148 edges and 28 faces per tile. It also checks that removing a face or decreasing the endpoint parameter triggers a failure. The finite tests supplement the general proof.

The formal proof uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The key names in [Surface.lean](../../../../proofs/2026-12-21/v1/surface/Surface.lean) are

- `Surface.Strips.Net.Exact.concrete_region` for the full coefficient equivalence
- `Surface.Graph.Flags.colored_region` for its bipartite Euler-two restriction
- `Surface.Graph.Flags.count_free` for the 17-vertex bound
- `Surface.Graph.Flags.colored_euler` and `Surface.Graph.Flags.colored_slope` for the two sharpness statements

The formal argument for the slope uses capped bands. Sections 11–12 of the paper give another construction using square patches. The proof record covers 919 named Lean declarations, including supporting lemmas. Most are intermediate results.

With Tectonic and the required TeX resources, `tectonic paper.tex` regenerates the typeset paper. The exhibit uses local HTML, CSS and plain JavaScript. The renderer constructs two graphs from cyclic face lists, subdivides shared edges consistently, checks edge incidence and Euler characteristic, then projects spherical arcs onto a rotatable canvas. The proof does not depend on this rendering.

## Credit and scope

The proof packet was assembled **21 December 2026 at 04:17 UTC**. That date describes our retained evidence. It does not establish first public disclosure or worldwide priority.

[Filković, Proposition 4.4](https://arxiv.org/pdf/2612.01414#page=22) gives $4m\le 5(n-\chi)$, recovered in the limit as $\alpha$ grows. With the 17-vertex rule the upper estimate follows at $\alpha=4$ because each counted configuration would have 17 vertices. Our sharpness constructions show why its slope cannot be reduced. [Song](https://arxiv.org/abs/2612.06932) already gives the row at $\alpha=9$ on the sphere and projective plane. [Iansen](https://doi.org/10.5281/zenodo.25091089) and [Lee](https://github.com/skoll43/theta2610/blob/92ac69eb944610c8fd43f3f7de6fd0b532b366f0/thrackle.tex#L604-L738) give related inequalities with different counts or assumptions. [Daley](https://github.com/brian-egra/conway-thrackle-50-41/blob/07fa52c1f785e1fd7c8ef0927478accece24592b/paper/paper.tex#L122) lists the four theta exclusions for actual drawings. [Houlberg](https://github.com/joangorting/ainders-conway-thrackle-78a/releases/tag/v1.0.0) reports a stronger bound in that more restricted drawing problem.

In the literature examined through **21 December 2026**, we found no earlier proof of the full signed region in this normalization or the optimal $37/30$ slope under just these $H_{17}$ assumptions. We may have missed earlier or concurrent work. [Send an earlier reference or a correction](https://math.hopperlabs.ai/about#contact) so that it can be credited in a dated revision.

HopperLabs prepared this work with AI assistance. The mathematical claims are open to independent scrutiny. Code and formal sources use MIT. Paper, explanations and artwork use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).


## Dated evidence

Dates are in UTC. A dated draft records the statement available to us by that date. Replay times refer to recorded observations. Neither establishes priority.

- **2026-12-20 · Draft.** A dated draft gives the sharp 17-vertex bound and the signed coefficient region. Its examples use a different construction from the later formal proof.
- **2026-12-21 04:27:36 · Kernel replay.** The replay record covers the signed coefficient region and sharpness, including the capped-band construction.
- **2026-12-21 · Literature review.** Comparison with the cited work. This is the date of our search. Earlier or concurrent work may exist.
- **2026-12-21 · Publication.** First public edition of this preprint, version 1.
