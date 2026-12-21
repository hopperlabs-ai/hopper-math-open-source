# Credit and corrections

We publish early so others can inspect the evidence. We may independently rediscover earlier work. A missing citation establishes neither independence nor priority. We welcome corrections from authors, reviewers and readers.

[Open a correction or prior-work issue](https://github.com/hopperlabs-ai/hopper-math-open-source/issues/new?template=improvement.yml) with the following details.

- Paper title, release date, revision and result ID
- The precise statement, proof step or file in question
- A source and page or theorem number for earlier work, or a small reproducible example for an error
- How you would like to be credited

We record substantive changes here, with links to the affected versions. A correction should explain what changed and whether it affects the statement, proof or attribution. Preserve the earlier edition and publish any replacement under a new version.

## Release history

**2026-12-21 · K(4,6) figure and scope.** The [figure](visualizations/k46/) now prepares its WebGL lighting in a worker. The opening description in the [earlier edition](https://github.com/hopperlabs-ai/hopper-math-open-source/blob/0c2ae1fe01718f9903b6a07c2239c9660f1a902e/README.md) could be read as covering all pairs of columns. The 96 counts cover only the 24 pairs with one question on each side. The [check](benchmarks/k46/test.mjs) includes a same-side counterexample. This clarification leaves the proof, computation and original result unchanged.

**2026-12-19 · Repository edition v1** — [Two papers and three result records](releases/2026-12-19/v1/results.json) as available in the [original public collection](https://math.hopperlabs.ai/results/). The edition number identifies this archived snapshot. Earlier edits to the original pages may predate this archive.

The [catalog](catalog.json) maps results to papers by PDF digest. Its paths for releases and proofs are relative to the repository root. The PDF paths and file checksums within a release are relative to that release. The public snapshot preserves its original MathGraph branding, links and filenames.

See [licensing and attribution](LICENSE.md) for permission to reuse HopperLabs code, proofs, papers and media.
