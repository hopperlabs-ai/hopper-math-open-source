# The sharp balance gap at incomparability degree four

[Download the complete study](study.zip) · [Model and guide](https://math.hopperlabs.ai/results/width/) · [Film](film.mp4) · [Verify the files](SHA256SUMS)

**Running this guide.** Unzip `study.zip` first. Local paths and commands below are relative to the `width` folder in that archive. [Replay instructions](../../../../REPRODUCE.md) cover a full repository checkout.

**HopperLabs · 21 December 2026 UTC · Version 1 · Preprint**

[Paper](paper.pdf) · [Typesetting source](paper.tex) · [Open the working model](https://math.hopperlabs.ai/results/width/) · [Count the paths](check.py) · [Main theorem](../../../../proofs/2026-12-21/v1/width/FourWidth.lean#L313)

## The workshop bet

Two crews work through numbered jobs. Each crew keeps its own order. A few jobs have to wait for the other crew to finish something first. Write each legal schedule on one slip of paper and draw one slip uniformly. Before you unfold it, a friend asks which of two jobs came first.

Your friend chooses **which pair** to ask about. You get to predict the likelier order. How often can your friend make you lose?

Try a small workshop. X has three jobs and Y has two. X3 has to wait for Y1 and Y2 has to wait for X1. These are the only special rules. A letter means the crew takes its next job.

| X1 comes first | Y1 comes first |
| --- | --- |
| XXYXY | YXXXY |
| XXYYX | YXXYX |
| XYXXY | YXYXX |
| XYXYX | |
| XYYXX | |

Guess X1, and you lose on three slips out of eight. Compare X3 with Y1 instead and you can never lose. Your friend can do no better than a loss rate of 3/8, even after checking every pair. This best achievable minority share is the **balance constant**. Picking a crew by a fair coin at each fork would give the wrong distribution over slips.

## Try to make every comparison predictable

Open [the offline model](https://math.hopperlabs.ai/results/width/) with the included [script](scene.js) and [stylesheet](style.css). No server or network is needed. Play the 42-second tour, or follow these steps.

1. Choose **5 jobs**. Compare X1 and Y1. Toggle the order with the button below the score. The white path changes. The fraction stays fixed because the rule book and the eight slips stay the same.
2. Select X3 and Y1 to make the score zero. **Best pair** restores a maximally uncertain comparison. Use the schedule arrows to see every slip.
3. With **10 jobs**, there are 106 slips. The best comparison has 37 on the minority side. Even the best question lets you win about 65.09% of the time.
4. Switch to **34**, **50** and **66 jobs**. The number of slips explodes. Their best split moves toward 34.88434596% on the smaller side. At eight decimal places two distinct values can look identical.

Drag the view or focus it and use the arrow keys. Home restores the camera. The towers follow the fixed orders within each crew. Their height highlights the chosen jobs. It does not represent elapsed time. The selectors work even when a tower is hidden. The model numbers jobs from 1. The paper uses indices starting at 0.

## The exact guarantee

A finite partial order has **width two** when some pair is incomparable and no three elements are pairwise incomparable. By Dilworth's theorem the jobs can be arranged into two chains. A legal schedule is a linear extension. Two jobs are incomparable exactly when both relative orders are possible.

Suppose every job has at most **four** incomparable neighbors. Exclude schedules built by concatenating blocks of just two kinds, single jobs and triples with exactly one comparison. Those triples give the familiar one-third example, and concatenation cannot improve the score.

Every eligible order admits a comparison with minority probability strictly greater than

$$
D_4=\frac{68257-27\sqrt{433}}{194056}=0.34884345959279543\ldots
$$

No larger number works for all such orders. No finite eligible order attains the limit. Without the four-neighbor rule the sharp guarantee is slightly smaller.

## Why the proof works

Count how many X jobs might be finished after each step. At a given step those possible counts form one interval. The two ends of the interval either stay put or advance by one. That leaves four kinds of move. A long schedule becomes a path through this strip of possibilities.

If every comparison were too predictable, then at each step one state would have to separate two small tails of the path distribution. Follow these states through the strip. A finite set of integer certificates leaves only a few ways to continue. One continuation gives a job with five incomparable neighbors. The remaining continuation must repeat an eight-step block forever. Neither can occur in a finite workshop with the stated rules.

To approach the limit, use a growing string of repeats, add two steps in the middle and reflect the first half. The extension counts across a repeat change by the matrix with rows $(42,27)$ and $(32,21)$. The corresponding ratio converges to a fixed point. That is where the square root in the answer comes from.

This calculation gives a test for software that counts or samples legal orders. It assumes every legal schedule is equally likely. Real workshops have deadlines, uneven job lengths and scheduling preferences that this model omits.

## Check the evidence

Run these commands from the unpacked study folder with Python 3.9 or newer. The checker uses only the standard library.

```sh
python3 -IB check.py
python3 -IB check.py lean/Width.lean
```

The first command checks transfers, corner inequalities and seven reflected examples using integer and rational arithmetic. The second reads the numerical tables as data and checks 655, 498 and 364 branch exclusions. It also checks possible early endings directly. The Lean development handles short orders by a separate classification. The Python calculation depends on the supplied certificates and does not establish the reduction from arbitrary partial orders on its own.

| What to inspect | Source |
| --- | --- |
| From finite partial orders to path counts, finite searches and limiting examples | [Width.lean](../../../../proofs/2026-12-21/v1/width/Width.lean) |
| The five-neighbor obstruction, strict lower bound and greatest lower bound | [FourWidth.lean](../../../../proofs/2026-12-21/v1/width/FourWidth.lean) |
| Exact formulas for convergence | [RatesWidth.lean](../../../../proofs/2026-12-21/v1/width/RatesWidth.lean) |
| How the answer changes with the degree cap | [DegreeWidth.lean](../../../../proofs/2026-12-21/v1/width/DegreeWidth.lean) |
| Isolation and uniqueness at degree three, including ordinal sums | [IsolationWidth.lean](../../../../proofs/2026-12-21/v1/width/IsolationWidth.lean) |

Use [build.sh](../../../../proofs/2026-12-21/v1/width/build.sh) with Lean 4.35.0 and built Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The main declaration is `WidthTwo.Four.sharp_degree_four`. The additional library results have separate scopes and may overlap prior work.

## Credit and priority

[Boren's Conjecture 6.1](https://github.com/benboren/width2-balance-bounds/blob/d42b121bf44d3adba363d80532eb97d1c2f673f1/paper/main.tex#L515-L526) gives the exact degree-four target. The published lower estimate was 0.3488434595. Boren and [Dolores-Cuenca and Mendoza-Cortes](https://arxiv.org/abs/2612.29035) gave the limiting examples. [Chen](https://github.com/Qalaisa/random-linear-extensions/tree/382781867d8bce2eae2dc37c2a7b8887954b864d/balance-gaps) and [Ye](https://doi.org/10.5281/zenodo.25435625) report the unrestricted width-two constant. [Olson and Sagan](https://arxiv.org/pdf/1706.04985v2#page=16) already exhibited the ten-point value.

Our claim concerns the **matching universal lower bound under the four-neighbor rule**. To the best of our knowledge from the sources checked through 21 December 2026 UTC, we found no earlier proof of that statement. We do not claim priority for the constant, the examples or the general width-two result. The full one-third–two-thirds conjecture remains outside the scope of the paper.

HopperLabs used AI assistance for research, proof development, checking and presentation. This work has not been peer reviewed. [Send a correction or earlier reference](https://math.hopperlabs.ai/about#contact). Credit HopperLabs with the title, date and version used. Original code and formal source are available under MIT, with the article and illustrations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).


## Dated evidence

Dates are in UTC. A dated draft records the statement available to us by that date. Replay times refer to recorded observations. Neither establishes priority.

- **2026-12-21 · Draft.** A dated draft states the universal degree-four inequality and the matching infimum. An earlier result for a special family did not cover the whole class.
- **2026-12-21 04:22:49 · Kernel replay.** The five modules in this edition were recorded as replayed, including the universal lower bound and the limiting construction.
- **2026-12-21 · Literature review.** Comparison with the cited work. This is the date of our search. Earlier or concurrent work may exist.
- **2026-12-21 · Publication.** First public edition of this preprint, version 1.
