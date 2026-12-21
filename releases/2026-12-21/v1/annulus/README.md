# Higher Neumann modes on a circular annulus

[Download the complete study](study.zip) · [Model and guide](https://math.hopperlabs.ai/results/annulus/) · [Film](film.mp4) · [Verify the files](SHA256SUMS)

**Running this guide.** Unzip `study.zip` first. Local paths and commands below are relative to the `annulus` folder in that archive. [Replay instructions](../../../../REPRODUCE.md) cover a full repository checkout.

**HopperLabs · 21 December 2026 UTC**
[Result and interactive model](https://math.hopperlabs.ai/results/annulus/) · [Research paper](https://math.hopperlabs.ai/results/annulus/paper.pdf) · [Typesetting source](paper.tex) · [Formal proofs](../../../../proofs/2026-12-21/v1/annulus/) · [Finite checker](check.py)

## Which wave gets closest to the prediction?

Picture a shallow circular pool with a round island in the middle. At either vertical wall the water can rise and fall. In an ideal standing wave, the slope straight into the wall is zero. A mathematician calls this a **Neumann boundary condition**.

Draw a line straight across the pool. A wave can rise on one side of the line as it falls on the other. The water right on the line stays level. Rotate that pattern a quarter turn and you have a second, independent wave with the same tone. A second family has two crossing lines and four alternating lobes. It also has a pair of independent orientations.

Now count how many independent wave patterns have energy **strictly below** a chosen cutoff. Count the constant pattern once at energy zero. The first positive tone contributes two more patterns as soon as you pass it. At the second positive tone the count is still three. Move slightly higher and the count jumps to five.

A simple prediction gives a straight line. The actual count is a staircase. The vertical gap between them is the **surplus**. Above the first positive tone, which energy makes the gap smallest?

- A small island gives a clear answer. Up to one tenth of the pool radius, the second positive tone wins uniquely.
- At half radius, the cutoff 39.5 beats the second positive tone. The proof establishes a gap of more than 1/32 of a mode between these two surplus values.
- In a narrow ring the second positive tone wins uniquely again. The guarantee applies from 25/26 of the outer radius up to, and excluding, 1.

So the set of winning radius ratios is **disconnected**. There is still room to discover exactly where the changes occur and which other tones win.

## Run the experiment

Open [exhibit/index.html](https://math.hopperlabs.ai/results/annulus/) in a modern browser with JavaScript enabled. Keep [scene.js](scene.js) and [style.css](style.css) alongside it. No installation, server or network connection is needed.

1. Start **Play tour** for a 45-second guided comparison, or select **Half** and **Show the second tone**.
2. Read the two white distances on the staircase. The filled dot gives the count at a jump. At half radius the second tone has energy about 7.189, giving a surplus about 1.652. At 39.5 the count is exactly nine and the surplus is 1.59375.
3. Pick **Small** or **Thin**. Notice how the distances change. Changing the island changes the whole spectrum. Changing the displayed wave on the same ring only changes the pattern being shown.
4. Set **Interior nodal circles** to 1 and **Nodal diameters** to 0. The inner and outer parts of the water move in opposite directions. In a very thin ring it costs a great deal of energy to make that radial change.

Drag the surface or focus it and use the arrow keys to rotate. Home restores the view. The wave can be paused, and the experiment respects reduced-motion preferences. The vertical scale and playback speed are illustrative. The underlying domain is a flat, two-dimensional annulus. Energy here scales as frequency squared.

The model solves a radial equation by finite volumes on 112 and 224 cells, estimates energies by grid extrapolation, and displays one real orientation of a mode. The spectrum chart ends at energy 40. Estimates near a step can move a count across the cutoff. The proofs use analytic estimates and exact arithmetic.

## Exact statements

Set the outer radius to 1, take an inner radius $0<\rho<1$, and write $D=1-\rho^2$. Let $\nu_k$ be the variational Neumann eigenvalues in increasing order with multiplicity, starting at $\nu_0=0$. The first two positive levels satisfy $\nu_1=\nu_2<\nu_3=\nu_4$. Define

$$
N_\rho(E)=\#\{k\ge 0:\nu_k<E\},\qquad
S_\rho(E)=N_\rho(E)-DE/4.
$$

The area of the ring is $\pi D$, so $DE/4$ is the leading Weyl count. For every radius in this open interval,

$$
D\nu_k<4k-\frac{17}{20}\sqrt{k}\quad(k\ge 2),\qquad
D\nu_k<4k-\frac{21}{20}\sqrt{k}\quad(2\le k\le8).
$$

Let $\beta$ be the first positive zero of the derivative of the Bessel function $J_2$. The sharp lower bound across all these rings and all energies above the first positive level is

$$
\inf_{0<\rho<1,\ E>\nu_1(\rho)} S_\rho(E)
=3-\frac{\beta^2}{4}\ \in (0.667909,\,0.66790925).
$$

Every admissible pair lies strictly above the infimum. A sequence of admissible pairs approaches it exactly when the count eventually equals three, $\rho\to0$ and $E\to\beta^2$. The approach along the second positive level has an explicit error bound,

$$
0\le S_\rho(\nu_3)-\left(3-\frac{\beta^2}{4}\right)-\frac{\beta^2\rho^2}{4}\le62\rho^4.
$$

For physical radii $0<r<R$, set $\rho=r/R$. Physical eigenvalues are $\nu_k/R^2$. Replace $D$ by $R^2-r^2$ in the physical inequalities and divide the comparison energy 39.5 by $R^2$.

## Inspect the evidence

From this directory, use Python 3.9 or newer. The checker uses the standard library alone.

```sh
python3 check.py --quick
python3 check.py
```

The first command tests the Bessel bracket, polynomial signs at half radius, low ranks, thin rings and angle bounds. It also requires four intentionally damaged witnesses to fail. The second adds **1,029 ranks, 12,457 interval cells, 89,486 phase rows and 9,588 trial rows**. It reads the lists in [CheckedTable.lean](../../../../proofs/2026-12-21/v1/annulus/CheckedTable.lean) as data. An invalid witness yields a nonzero exit code. These checks audit finite computations. The analytic theorems and their dependencies require Lean.

| Question | Where to read |
| --- | --- |
| What is the spectrum, and how are multiplicities counted? | [Annulus.lean](../../../../proofs/2026-12-21/v1/annulus/Annulus.lean), including `full_rayleigh`, `higher` and `first_eight` |
| How do the rank certificates cover continuous intervals? | [CheckedNat.lean](../../../../proofs/2026-12-21/v1/annulus/CheckedNat.lean) and [CheckedTable.lean](../../../../proofs/2026-12-21/v1/annulus/CheckedTable.lean) |
| Why is the restricted infimum sharp? | [AfterAnnulus.lean](../../../../proofs/2026-12-21/v1/annulus/AfterAnnulus.lean), including `second_pair`, `sharp_after_first` and `after_first_iff` |
| Why does the minimizer change? | [RadiusRegimes.lean](../../../../proofs/2026-12-21/v1/annulus/RadiusRegimes.lean), including `outer_ranges` and `half_competitor` |
| How does the argument apply in ordinary planar coordinates? | [Cartesian.lean](../../../../proofs/2026-12-21/v1/annulus/Cartesian.lean), including `cartesian_minmax`, `disconnected`, `physical_eq` and `physical_excess` |

The formalization connects the polar energy completion with Cartesian energy and mass integrals on regular test functions, including arbitrary physical radii. It does not separately construct the distributional weak-derivative definition of the Sobolev space. The recorded checks use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## What the result adds

[T. V. Anoop, Vladimir Bobkov and Pavel Drábek](https://arxiv.org/pdf/2102.05932v2#page=8) proved the ordering of the first two angular pairs in Lemma 2.3 and Corollary 2.4 of their October 2021 preprint, [published in 2022](https://doi.org/10.1137/21M1407227). Their index 1 is our index 0. We use that ordering as background and give a proof with quantitative estimates here.

[Dai and Sun](https://arxiv.org/html/2610.05146v2#S6.SS3) established the annulus case of the Neumann Pólya inequality and studied uniform corrections. [Li](https://arxiv.org/abs/2610.31464v1) developed related inverse-action estimates. [Filonov, Levitin, Polterovich and Sher](https://arxiv.org/abs/2402.06956v3) give relevant phase bounds. [Zixuan He's earlier public record](https://api.datacite.org/dois/10.5281/zenodo.24802491) announced the sharp all-index coefficient and a coefficient of $2/3$ from index two. We credit that announcement. Its deposited proof was unavailable for inspection during review.

The statement starting at index two matters. He also announced larger corrections for sufficiently high indices. The new comparison is uniform over every index from two onward.

The coefficient $17/20$ improves the announced $2/3$ over the same range. It tightens the subtracted term, and the best coefficient for this range remains open here. To the best of our knowledge on **21 December 2026 UTC**, the uniform improvement for all $k\ge 2$, restricted sharp surplus and change of minimizer are candidates for original contributions. This date records the evidence reviewed. Priority and external peer review remain unconfirmed. Earlier references and corrections are welcome through the [source repository](https://github.com/hopperlabs-ai/hopper-math-open-source).

These estimates can bracket ideal resonance energies and provide checks for numerical eigensolvers. They do not predict the behavior of every real fluid or curved shell. The model omits depth variation, damping and forcing.

**Attribution.** HopperLabs, *Higher Neumann modes on a circular annulus*, 21 December 2026 UTC. AI-assisted research and exposition. Software and proof source are offered under MIT. Text and media are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

### Why the first eight indices get no separate novelty claim

[Dai and Sun, Proposition 6.7 and Appendix A](https://arxiv.org/html/2610.05146v2#S6.SS2) give angular trial functions and a radial polynomial. Here is an independent calculation using their trials. It provides a second route to the small-index part of the paper. The authors give individual subtractions, so the comparison below is our deduction.

Set $D=1-\rho^2$. The angular pairs for orders one through four have upper bounds $112/33$, $75/8$, $552/31$ and $1120/39$ on the unit-outer-radius scale. Multiplying by $D<1$ already gives $D\nu_k < 4k - (21/20)\sqrt{k}$ for $k=2,3,4,6,8$. To see what happens at the two remaining indices, let $w=1-s^2$, where $s$ is the radial coordinate. Removing the weighted mean from the radial trial leaves $(3w^2-D^2)/2$. Under the weight $s\,ds$ its squared norm is $D^5/10$ and its Dirichlet energy is $6D^3-9D^4/2$. Thus $D$ times its Rayleigh quotient is $60/D-45$.

- At $k=5$, if $D\le 0.99$ use the third pair to get $D\nu_5 < 0.99(552/31)$. Otherwise take the flat function, the first two pairs and the centered radial trial. The maximum scaled quotient is bounded by $\max(75/8,60/0.99-45)$. Both bounds are less than $20-(21/20)\sqrt5$.
- At $k=7$, if $D\le 7/8$ use the fourth pair to get $D\nu_7 < (7/8)(1120/39)$. Otherwise keep three pairs with the flat and radial functions, giving the bound $\max(552/31,165/7)$. Both bounds are less than $28-(21/20)\sqrt7$.

This calculation uses the earlier trial spaces. The paper and formal sources use their own low-index estimates. Extending the correction uniformly beyond these indices is a separate issue.


## Dated evidence

Dates are in UTC. A dated draft records the statement available to us by that date. Replay times refer to recorded observations. Neither establishes priority.

- **2026-12-21 · Draft.** A dated draft states the improved coefficients 17/20 and 21/20. Subsequent arguments address the sharp counting surplus and the change of minimizer.
- **2026-12-21 04:27:36 · Kernel replay.** The first five modules cover the higher-mode estimates, sharp surplus and disconnected set of minimizing radii.
- **2026-12-21 07:13:53 · Kernel replay.** The Cartesian trial-function supplement was then verified alongside the same five modules. This is the six-module edition below.
- **2026-12-21 · Literature review.** Comparison with the cited work. This is the date of our search. Earlier or concurrent work may exist.
- **2026-12-21 · Publication.** First public edition of this preprint, version 1.
