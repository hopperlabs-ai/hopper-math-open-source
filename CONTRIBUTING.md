# Improve a result

[Submit evidence](https://github.com/hopperlabs-ai/hopper-math-open-source/issues/new?template=improvement.yml) · [Read the correction policy](CORRECTIONS.md) · [Try the benchmark](benchmarks/k46/)

We welcome earlier references, counterexamples, clearer figures, faster computations and stronger proofs. You can report a gap without knowing the fix.

## Send a reproducible comparison

1. Identify the result, date, revision and exact statement or line. Include a permanent link to your baseline commit.
2. State what changes. Distinguish a smaller proof, a stronger theorem, a faster implementation and a different explanation. Spell out assumptions and limits.
3. Supply a public example or source, exact commands, versions, expected output and any failures. For a proof include its theorem statement and axiom report. For a computation include all witnesses and the verification method.
4. Credit earlier work with a reference and page or theorem number. Describe AI assistance and what a person checked. Include only public material you have permission to share. Tell us how to credit you.

For the [K(4,6) exercise](benchmarks/k46/), compare against the same CSV, group order and eight bounds. Keep the recorded baseline unchanged. Add a separate implementation and compare its complete output with the exhaustive search, including perturbed targets. State the cost measure and account for any preprocessing. If reporting runtime, record hardware, software, warmups, trial counts, median and spread.

## Prepare a pull request

Keep published files under `releases/` and `proofs/` unchanged. Place additional evidence alongside the affected benchmark or visualization. Report substantive corrections for a new release. Check [licensing](LICENSE.md) and list third-party materials and terms.

```sh
python3 tools/verify.py
node --check visualizations/k46/main.mjs
node --test benchmarks/k46/test.mjs
```

## Cite the work you used

Use the individual paper title, authors as credited, publication date, result URL and exact edition. Include a commit permalink for source and the input settings for figures.

> HopperLabs. *When pair counts force a large move*. 19 December 2026. K(4,6), edition v1. [Paper](https://github.com/hopperlabs-ai/hopper-math-open-source/blob/0d52df9a7ed1edc6577d50637dca5483bbc9eba9/releases/2026-12-19/v1/k46/paper.pdf). [Result and caveats](https://math.hopperlabs.ai/results/k46/).

The [citation file](CITATION.cff) describes the collection. Cite the original researchers separately for prior results. Discovery dates and the absence of a citation cannot establish priority.
