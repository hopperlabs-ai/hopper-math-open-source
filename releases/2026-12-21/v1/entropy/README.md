# The exact three-cell entropy game under a maximal correlation cap

[Download the complete study](study.zip) · [Model and guide](https://math.hopperlabs.ai/results/entropy/) · [Film](film.mp4) · [Verify the files](SHA256SUMS)

**Running this guide.** Unzip `study.zip` first. Local paths and commands below are relative to the `entropy` folder in that archive. [Replay instructions](../../../../REPRODUCE.md) cover a full repository checkout.

**HopperLabs · 21 December 2026 UTC · Probability and information theory**

[Read the paper](paper.pdf) · [Explore the experiment](https://math.hopperlabs.ai/results/entropy/) · [Reproduce the example](check.py) · [Paper source](paper.tex)

**Research status.** The exact game value and the strict gap below have formal Lean proofs. Our literature review through 21 December 2026 UTC found no earlier proof of these precise results. Priority is provisional. The paper has not been peer reviewed.

## One lamp, two hidden settings

Imagine a lamp that lights when *any* of its inputs is on. You can see the types of inputs before the lamp lights.

- An **always-on** input settles the answer immediately.
- If every input is **always off**, darkness is certain.
- A **fair** input obeys a coin flip. All fair inputs share the same coin.

When there is a fair input and no always-on input, the lamp is exactly as unpredictable as one fair coin. An information theorist calls this **one bit**. In every other case the types already tell you the answer, so the remaining uncertainty is zero.

Now put someone in charge of the input supply. Before each round they choose a hidden setting, then draw the input types independently with replacement according to that setting. They can vary the mix between rounds while keeping the overall proportions fixed. How little uncertainty can they leave?

A correlation cap limits the resemblance between two input draws from one round. More precisely, it limits the largest absolute correlation between any two nonconstant real-valued functions of the two types, one per draw. A zero cap means the hidden mix cannot vary. A cap of one allows any variation consistent with the overall proportions. This cap applies to the input types. The designer still controls how the fair switches are wired **after** seeing the types.

## A complete example

Take three inputs, a cap of ½ and average proportions of ¾ fair, ⅛ always off and ⅛ always on. The supplier can do as well as possible using the following two settings.

| Setting | Chance of this setting | Fair | Always off | Always on |
|---|---:|---:|---:|---:|
| A | 14/15 | 45/56 | 1/16 | 15/112 |
| B | 1/15 | 0 | 1 | 0 |

Check the average fair share by multiplying 14/15 by 45/56. It is exactly ¾. Setting B forces darkness. Under setting A, the probability of no always-on inputs is (45/56 + 1/16)³. Removing the all-off case leaves the probability of a round worth a bit. The resulting average is **30411/50176 bits**, about 0.606087.

With a fixed mix the same average proportions leave 171/256 bits, about 0.667969. The hidden variation matters.

## What the theorem adds

Let *p* be the mean fair share and *q* the mean always-off share. Require *p*, *q* and 1 − *p* − *q* to be strictly positive. For any integer number of inputs *k* ≥ 2 and cap *r* between zero and one, the designer can use a shared coin to attain the largest possible uncertainty on every input word simultaneously. The adversary can always attain the worst case with **at most two settings**, even though arbitrary distributions of settings are permitted.

If a setting has fair share *x* and always-off share *y*, its expected score is

$$G_k(x,y)=(x+y)^k-y^k.$$

Theorem 1 expresses the optimal average score as the minimum of one explicit convex function over a closed interval. There is a subtle point here. Some allowed mixtures have variances *below* the search interval. A separate supporting inequality on the entire probability triangle proves they cannot beat the answer. Pages 3–5 give the argument and an explicit way to construct the settings.

### Why an appealing shortcut fails

Keep just the rounds where the first input was fair and average the hidden proportions in those rounds. It is tempting to use those two averages to predict the score directly. They give a lower estimate by convexity. The estimate can fall below what any admissible mixture can achieve with the shared coin.

In the three-input example, a second legal mixture from Theorem 2 gives the following values.

| Quantity | Bits, rounded |
|---|---:|
| Estimate using the tilted averages | 0.605918071 |
| Smallest score over all mixtures with the shared coin | 0.606086575 |
| Actual score of the second mixture | 0.633889032 |

The theorem proves a strict gap for **every** cap strictly between zero and one at these same proportions and arity. Even exact, achievable average data can be insufficient for this optimization.

## Explore the geometry

Open `exhibit/index.html` from the [portable download](study.zip) in a browser with JavaScript enabled. All code runs locally. The tour takes 40 seconds, has visible captions and supports pause, resume and reduced motion.

1. Drag the surface or use the arrow keys while the plot is focused. Press Home to recenter. Each corner of the floor puts every input into one type. Height is the expected score from that setting.
2. Move the cap from zero to one. The line joins the settings A and B. The gold point on the line has their weighted height at the **fixed** average proportions.
3. Switch from three inputs to six, or change the average mix. The display solves the one-variable problem again. The table gives the corresponding settings.
4. In **Wire a single round**, cycle individual inputs and switch the common coin between its two faces. This isolated three-input example lets you study one visible word without changing the distribution above.
5. Select **Test the shortcut**. The visualization returns to the three-input proportions in Theorem 2. For an interior cap the pink point shows the actual trial score. The comparison displays the gap numerically.

The lamp is an analogy for one bitwise union. Its coin wiring represents a joint distribution with prescribed marginal probabilities. Physical bulbs, electrical noise and power consumption play no role. The cap restricts statistical dependence across draws. The common coin remains available at every cap.

## Check the mathematics

Run the standard-library checker with Python 3.9 or newer from this directory.

```sh
python3 check.py
python3 check.py 3/4 1/8 1/2 3 --fractions
python3 check.py 1/5 2/5 1/4 4 --bits 48
```

Arguments are the average fair share, average always-off share, correlation cap and number of inputs. Decimal or rational strings are accepted. The checker supports 2–64 inputs and 1–192 bisections. The mathematical theorem has no upper arity limit. The optional fraction display keeps both endpoints exact. Decimal displays are rounded.

The checker brackets the convex minimum by rational subgradients and verifies an upper witness by checking the two means, the probability constraints, the covariance matrix inequalities and the score. The default test suite covers 216 enclosures, 99 strict gaps, 295 three-atom comparisons, direct word enumeration through four inputs and three deliberately invalid controls. These tests illustrate and challenge the formula. The universal proof is separate.

| Where to look | Principal formal declaration |
|---|---|
| [Exact game value and two settings](../../../../proofs/2026-12-21/v1/entropy/Entropy.lean) | `CellGame.Bit.exact_game` |
| [Support on the full triangle](../../../../proofs/2026-12-21/v1/entropy/Entropy.lean) | `CellGame.Kernel.complementary` |
| [Three-input closed form](../../../../proofs/2026-12-21/v1/entropy/Interior.lean) | `CellGame.Bit.Interior.exact_cubic` |
| [Strict gap on feasible data](../../../../proofs/2026-12-21/v1/entropy/Interior.lean) | `CellGame.Bit.Interior.feasible_moment_gap` |

The recorded verification used Lean 4.35.0 with Mathlib. The formal law acts by positive normalized linear expectation on continuous functions, and includes every probability distribution on the triangle. The paper uses familiar probability notation. To typeset it again, run `tectonic paper.tex` or use XeLaTeX with Latin Modern fonts and the packages named in the source.

## Scope and earlier work

The formula can test the sharpness of approximations in single-coordinate information-theoretic arguments. It applies when the supplier chooses the distribution of hidden settings and the designer chooses the bits for each word. It gives **no new frequency bound** for the union-closed sets conjecture. An unrestricted coupling of input types or a protocol using several coordinates can obey different constraints.

The cap applies to sampled letters. If two letters both call for a fair coin, the resulting bits can be perfectly correlated conditional on that word. Imposing a cap below one on the latter correlation would change the game.

[Blue’s formal two-component construction](https://github.com/EmbarkBlue/math/blob/v1.0.0/frankl-union-closed/Lean/FranklUniversalBarrier.lean#L835-L901) already supplies a separated witness. With mean fair mass $p$, always-off mass $q$ and a feasible weight $\lambda$, choose a setting with fair fraction $p/\lambda$ and no always-off symbols with probability $\lambda$. Otherwise the fair fraction is zero and the always-off fraction is $q/(1-\lambda)$. The resulting shared-coin score is $p^k/\lambda^{k-1}$. Existence of such a strategy supplies an upper bound. The optimization must also rule out lower scores from other admissible mixtures.

[Lei Yu](https://arxiv.org/abs/2212.00658) developed maximal-correlation tools for union-closed sets. [Jingbo Liu](https://arxiv.org/abs/2306.08824) studied conditionally independent sampling and a two-product reduction for another optimization. We credit the related hiding constructions and three-point arguments by [Andrew Moffat](https://github.com/moffatstudio/union-closed-constant/blob/6387746b7bede2bf8e46dd18ac5a082360c2e895/paper/paper.tex), [Lluis Eriksson](https://airr.science/papers/ARR-2026-2BGYGXV08Q9WW940/versions/v1/ARR-2026-2BGYGXV08Q9WW940-v1.pdf) and [Joey Blue](https://airr.science/papers/ARR-2026-5KT2RC118R933SCX/versions/v1/ARR-2026-5KT2RC118R933SCX-v1.pdf). [Blue’s two-setting construction](https://github.com/EmbarkBlue/math/blob/e09e588447aff455bc6fac056b6b99d62d4bdefa/frankl-union-closed/paper.tex#L367-L443) already uses the same three input types for a two-copy obstruction with small fair mass and any positive cap. We claim novelty provisionally for the full restricted-interval formula and the strict feasible-moment gap.

This research and its presentation used AI assistance. [Send an earlier reference or correction](https://math.hopperlabs.ai/about#contact) with the affected statement. Code and Lean proofs are released under MIT. The paper, figures and exposition are released under CC BY 4.0. Cite HopperLabs, *The exact three-cell entropy game under a maximal correlation cap*, 21 December 2026 UTC, with the version or commit examined.


## Dated evidence

Dates are in UTC. A dated draft records the statement available to us by that date. Replay times refer to recorded observations. Neither establishes priority.

- **2026-12-20 · Draft.** A dated draft gives the interval minimum and the two-setting construction for positive means. It does not yet establish the strict gap at feasible moments for every interior cap.
- **2026-12-21 04:42:01 · Kernel replay.** The replay record covers the exact game and the strict feasible-moment gap for three inputs at the specified means.
- **2026-12-21 · Literature review.** Comparison with the cited work. This is the date of our search. Earlier or concurrent work may exist.
- **2026-12-21 · Publication.** First public edition of this preprint, version 1.
