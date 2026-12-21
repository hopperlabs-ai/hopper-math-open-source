# 24 switches, one report

[Open the figure](https://math.hopperlabs.ai/observatory/k46/) · [Read the result](https://math.hopperlabs.ai/results/k46/) · [Benchmark](../../benchmarks/k46/) · [Suggest a change](../../CONTRIBUTING.md)

Imagine a survey of 24 people with four questions in one section and six in another. Each person has a rail. The top and bottom positions encode the two answers to question T. Hold the other nine answers fixed and flip each T answer in turn.

1. Open [Table A](https://math.hopperlabs.ai/observatory/k46/?n=0&h=1). Three people answered yes to both T and H1. Look for the three gold beads.
2. At [eight switches](https://math.hopperlabs.ai/observatory/k46/?n=8&h=1), only 76 counts match. Read the underlined cells to see which counts changed for this pair.
3. In [Table B](https://math.hopperlabs.ai/observatory/k46/?n=24&h=1), three people again answered yes to both questions. Every row changed. All 96 reported counts agree.

The slider follows one fixed order. The [formal statement](../../proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean#L84) rules out any third table with that report, up to permutations of its rows. The example matters for synthetic data. Agreement on a selection of summaries leaves room for different individual records. It gives no general guarantee about privacy.

## Reproduce a view

The folder is a portable static site. Serve these four files together with the entry point at a directory URL ending in a slash. No account, external requests or build step is needed for the model.

```sh
python3 -m http.server --directory visualizations/k46 --bind 127.0.0.1 8080
```

Open [the local figure](http://127.0.0.1:8080/?n=8&h=1). The URL records the number of switched rows in `n` (0 through 24) and the right question in `h` (1 through 6). The camera angle does not affect the data. Use the arrow keys to rotate and Home to reset when the model has focus.

- [model.mjs](model.mjs) expands the eight groups from the [archived diagram](../../releases/2026-12-19/v1/k46/demo.mjs) and recomputes all four cells for each pair.
- [main.mjs](main.mjs) projects two rings with a perspective camera. A WebGL 2 fragment shader lights each sphere. The Canvas renderer uses the same positions if WebGL is unavailable.
- [index.html](index.html) and [style.css](style.css) contain the controls and layout. The comparison table and text describe the selected pair independently of color.

Run `node --test benchmarks/k46/test.mjs` from the repository root to compare every step with the archived program and original counts. Cite the [original paper](../../releases/2026-12-19/v1/k46/paper.pdf) and include your figure URL and Git revision. [License terms](../../LICENSE.md) apply.
