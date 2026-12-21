# Hopper Math Open Source

[MIT code and proofs](LICENSES/MIT.txt) · [CC BY 4.0 papers and media](LICENSES/CC-BY-4.0.txt) · [Scope and exclusions](LICENSE.md)

[Read the research](https://math.hopperlabs.ai/) · [Explore the figures](#explore-the-figures) · [Reproduce the results](REPRODUCE.md) · [Browse the catalog](catalog.json) · [Suggest a correction](CORRECTIONS.md)

**How much can two tables differ if all 96 reported counts agree?** In one survey, every row can change. The report compares each of four questions with each of six others. A pair from the same side can tell a different story. Try changing the rows, inspect the counts or follow the proof.

## Start with 24 switches

[Rotate the model](https://math.hopperlabs.ai/observatory/k46/) · [Read the renderer](visualizations/k46/) · [Compare searches](benchmarks/k46/) · [Submit an improvement](CONTRIBUTING.md)

Try [eight switches](https://math.hopperlabs.ai/observatory/k46/?n=8&h=1). Exactly 76 of the 96 counts still agree. After 24 switches all 96 agree again. The [benchmark](benchmarks/k46/) checks the fixed eight groups exhaustively and by matching two halves. Both methods recover the same two tables. The [proof](proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean#L84) also rules out tables outside those groups.

## Research companion

[Can exactly five people belong to a club?](research/2026-12-21/) · 21 December 2026

Two rosters agree on all four club sizes and every pair overlap. Four people belong to a club in one roster and six in the other. Why is five impossible? Follow the [classification for four sets](research/2026-12-21/#four-sets), [six-row bound for graphs with a small vertex cover](research/2026-12-21/#when-six-rows-suffice) and [two K(4,6) comparisons](research/2026-12-21/#two-comparisons-for-k46).

[Download the offline four-club figure](visualizations/four-sets/) · [Run the finite check](research/2026-12-21/check.py) · [Browse the declaration catalog](research/2026-12-21/catalog.json) · [Compare proof versions](benchmarks/k46/candidate.mjs)

## Papers

**19 December 2026** &nbsp; · &nbsp; Binary graph models &nbsp; · &nbsp; 2 papers, 3 results &nbsp; · &nbsp; Awaiting peer review

### 01 &nbsp; [When pair counts force a large move](releases/2026-12-19/v1/k3q/paper.pdf)

A move replaces rows while preserving a report of pair counts. How many rows do we need to change at once?

| Result | What the authors report | Follow the evidence |
| --- | --- | --- |
| [K(4,6)](https://math.hopperlabs.ai/results/k46/) | Two tables have identical cross-pair counts and no rows in common. The required move gives a **lower bound of 24**. The exact width remains open in this paper. | [Lean statement](proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean#L84) · [Counts](releases/2026-12-19/v1/k46/counts.csv) · [Enumeration](releases/2026-12-19/v1/k46/k46.py) |
| [K(3,q)](https://math.hopperlabs.ai/results/k3q/) | **Six rows suffice** for every q ≥ 3. The matching lower bound follows from work by Develin and Sullivant. | [Lean statement](proofs/2026-12-19/v1/k3q/SurveyThreeExact.lean#L49) · [Finite examples](releases/2026-12-19/v1/k3q/checks.py) |

### 02 &nbsp; [How large can a forced move be?](releases/2026-12-19/v1/complete-graph/paper.pdf)

For complete graphs, the paper gives upper and lower bounds of the same order for the logarithm of the Markov width. The [Lean proof](proofs/2026-12-19/v1/complete-graph/SurveyAffineChecks.lean#L592) covers the **lower bound**. The upper bound is a paper argument. The [Python reconstruction](releases/2026-12-19/v1/complete-graph/growth.py) compares counts in six examples.

[Read the statement and its limits](https://math.hopperlabs.ai/results/complete-graph/) · [Explore the construction](releases/2026-12-19/v1/complete-graph/walk.mjs)

## Explore the figures

| Interactive study | Source | Film |
| --- | --- | --- |
| [Switch rows on a cube](https://math.hopperlabs.ai/results/k46/#try) | [SVG and controls](releases/2026-12-19/v1/k46/demo.mjs) | [Watch](releases/2026-12-19/v1/k46/film.mp4) · [Captions](releases/2026-12-19/v1/k46/film.vtt) |
| [Explore the six-row example](https://math.hopperlabs.ai/results/k3q/) | [Figure](releases/2026-12-19/v1/k3q/demo.mjs) | [Watch](releases/2026-12-19/v1/k3q/film.mp4) · [Captions](releases/2026-12-19/v1/k3q/film.vtt) |
| [Follow the complete graph construction](https://math.hopperlabs.ai/results/complete-graph/) | [Model](releases/2026-12-19/v1/complete-graph/demo.mjs) · [Walkthrough](releases/2026-12-19/v1/complete-graph/walk.mjs) | Interactive only |

Run the following from the repository root with Python 3.9 or later. Open [the local collection](http://127.0.0.1:8080/) to use the figures without a research service. External links still point to the original websites.

```sh
python3 tools/verify.py
python3 -m http.server --bind 127.0.0.1 --directory releases/2026-12-19/v1 8080
```

## Evidence and attribution

HopperLabs reports machine checking with Lean 4.35.0 and separate exact computations. The [public record](releases/2026-12-19/v1/results.json) lists the individual statements, limitations, comparisons with previous work, theorem names and axioms. AI tools contributed to the examples, proofs, code, films and text. The papers had received no peer review at publication.

Independent rediscovery is possible. A missing citation carries no claim of priority. [Send earlier work or report a gap](CORRECTIONS.md) with a reference and the relevant statement.

Cite the paper title, HopperLabs, publication date and result page, plus the revision or Git commit you examined. [Citation metadata](CITATION.cff) covers the collection. [Release history and reuse](CORRECTIONS.md#release-history) records the scope of this edition.
