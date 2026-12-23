# Credit and corrections

We publish early so others can inspect the evidence. We may independently rediscover earlier work. A missing citation establishes neither independence nor priority. We welcome corrections from authors, reviewers and readers.

[Open a correction or prior-work issue](https://github.com/hopperlabs-ai/hopper-math-open-source/issues/new?template=improvement.yml) with the following details.

- Paper title, release date, revision and result ID
- The precise statement, proof step or file in question
- A source and page or theorem number for earlier work, or a small reproducible example for an error
- How you would like to be credited

We record substantive changes here, with links to the affected versions. A correction should explain what changed and whether it affects the statement, proof or attribution. Preserve the earlier edition and publish any replacement under a new version.

## Working collection

[Edition 1](releases/2026-12-21/v2/README.md) was posted on 21 December 2026 as working papers, companion studies and open questions. Quote the code and dated path when reporting a correction. Preserve the cited files and record any replacement under a new version with a description of the affected claim.

- M019 uses the weighted correction. M021 and M022 flag the group filter and the short landmark scan for further checks.
- M024 uses the two-block cyclic construction with threshold 20r + 10. Its worked checks do not establish the all-order statement.
- X21, X24 and X27 flag the remaining extension directions, scaling and selector bounds respectively. The review notes distinguish the calculations from their interpretations.
- M020 is retained for comparison with M020-B. The original six published preprints remain separate dated records. This collection does not certify a solution to a Millennium Prize Problem.

## Release history

**2026-12-23 · Six new papers, first editions.** [X40, X42, X45, X49, X52 and X54](releases/2026-12-23/v1/), with their programs. Each has a note on earlier work and on what it does not show. From this release on, a working paper may come with a `programs.zip`; `tools/verify.py` accepts it.

**2026-12-22 · J01, a conjecture that is false.** [J01](releases/2026-12-21/v2/j01/paper.pdf) conjectures that the support cost of the doubling chain of length L is at least L/2 (Conjecture C1 in Part II, section 6.3, and item 2 of section 10). The cost is exactly 2 for every length from 2 on, so the conjecture fails from length 5. Part 1 of Theorem K in [J02](releases/2026-12-21/v2/j02/paper.pdf) gives the upper bound, and Theorem S in [J03](releases/2026-12-21/v2/j03/paper.pdf) gives the exact value. J01 did not mention either. Its other statements and computations do not change. A corrected edition follows.

**2026-12-22 · J02, a missing condition and a credit.** Part I, section 5 of [J02](releases/2026-12-21/v2/j02/paper.pdf) and the counts at a Jacobian point are stated for every curve of genus n. From genus 3 on they need a curve that is not hyperelliptic. In genus 3 a hyperelliptic curve is a counterexample, because the union studied there is not a local complete intersection. The dimension 3n − 3 in Lemma 1 and in the table needs the same condition. Part II says that the doubling chain "costs six rows". Theorem K proves only that six rows are enough. The deformation of Schoen's surface is a theorem of C. Schoen, [A family of surfaces constructed from genus 2 curves](https://doi.org/10.1142/S0129167X07004175) (2007). Its semiregularity is described by C. Ciliberto, M. Mendes Lopes and X. Roulleau, [On Schoen surfaces](https://doi.org/10.4171/cmh/346) (2015). J02 did not credit them. A corrected edition follows.

**2026-12-22 · J04, two statements called proved that rest on a conjecture, and a credit.** In [J04](releases/2026-12-21/v2/j04/paper.pdf), item 7 of section 0 and the row "flower, m = 3" of the table in section 5 are called proved. They use Lemma F5, which needs Conjecture F4 of the same paper. Until the corrected edition is out, read them as true if F4 holds. The paper's last part shows an obstruction at second order. A public draft had already announced a negative answer to the same question, and J04 did not cite it: cm_symmetry_scout, [Weak semiregularity and obstructed bundles in algebraic families](https://rstation.ai/problems/hodge_conjecture/papers/51/v3), rStation, draft 51, version 3, 25 October 2026.

**2026-12-22 · M026, a main bound that was public first.** For nonnegative three-way tables of every size, [satoof2/minus-one-connectivity](https://github.com/satoof2/minus-one-connectivity) proved before us that one negative unit is enough, with a formalization in Lean. It has been public since 9 December 2026. It settles Conjecture 14 of [arXiv:2205.07167](https://arxiv.org/abs/2205.07167), and its case of three layers settles Problem 5.1 of [arXiv:2306.06270](https://arxiv.org/abs/2306.06270). [M026](releases/2026-12-21/v2/m026/paper.pdf) did not say so. No theorem or proof in it changes. A corrected edition follows.

**2026-12-22 · Credit for X14, second edition.** [X14, second edition](releases/2026-12-22/v2/) replaces the [first edition](releases/2026-12-21/v2/x14/paper.pdf), which did not cite R. Gounder and S. Schmidt, [Sharp thresholds for random Bernoulli convolutions](https://github.com/Kohze/random-bernoulli-convolutions/releases/tag/v1.0.0), public since 15 December 2026. For uniform contractions their paper already has the L^q criterion of Corollary 1.2, for every q > 0 and including equality, and the exponents of the Fourier spectrum. X14 allows more general contraction laws. We did not find its iterated logarithm laws in their paper. We compared statements and have not refereed their proofs. The bibliography now names X. Zhang correctly. The theorems and proofs are unchanged.

**2026-12-22 · A question of Gowers, version 1.** [Paper, checker and Lean proof](releases/2026-12-22/v1/gowers-cutoff/). It restates one result of [D12](releases/2026-12-21/v2/d12/paper.pdf) and [D14](releases/2026-12-21/v2/d14/paper.pdf) as a short paper with a formal proof.

**2026-12-22 · Credit for D10.** Section 1 of [D10](releases/2026-12-21/v2/d10/paper.pdf) gives a 23-point family that answers the strict-increase question of Kalai and Gowers. A [36-point counterexample with a Lean proof](https://github.com/richcfno1/formal-math-studies/tree/a3b2c78506/studies/kalai-size-increasing-injection) was published by `richcfno1` on 20 December 2026, before our collection. D10 makes no priority claim and does not cite it. The 23-point family and its counts are unchanged.

**2026-12-21 · Scheduling model 1.0.1.** The [original interactive tour](releases/2026-12-21/v1/width/) could stop before the first chapter when a browser reported a frame timestamp just before the click. The [corrected model and downloads](visualizations/width/v1.0.1/) start at zero in that case. The paper, formal proof, calculations, examples, film, credits and dates are unchanged. The catalog keeps the original study and records the four updated files under `visualizationUpdates`.

**2026-12-21 · Four preprints, version 1.** [Research record](releases/2026-12-21/v1/results.json). All dates here use UTC. The proof records, literature comparison and first public edition are dated 21 December. A record of the work on a date does not establish first discovery. Each study has a UTC chronology with the recorded verification times.

Dated drafts from 20 December include the surface inequality, the signed coefficient region and the exact interval optimization for the entropy game. The stronger entropy counterexample is supported by the 21 December proof. The annulus study distinguishes its original five modules from the later Cartesian supplement.

- [Width](releases/2026-12-21/v1/width/) resolves the degree-four lower-bound question. The proposed constant and limiting examples were known.
- [Annulus](releases/2026-12-21/v1/annulus/) improves an earlier announced coefficient and gives a sharp restricted surplus and a change of minimizer. The first two angular pairs were already known. The announcement of the earlier coefficient was available as metadata. We could not inspect its deposited proof.
- [Surface](releases/2026-12-21/v1/surface/) treats sharpness and the full coefficient region for locally sparse maps. Earlier rows and results for actual thrackle drawings are credited separately.
- [Entropy](releases/2026-12-21/v1/entropy/) gives an exact restricted game value and a strict gap at feasible tilted moments in a specified example. Related two-component constructions are earlier work.


**2026-12-21 · K(4,6) figure and scope.** The [figure](visualizations/k46/) now prepares its WebGL lighting in a worker. The opening description in the [earlier edition](https://github.com/hopperlabs-ai/hopper-math-open-source/blob/0c2ae1fe01718f9903b6a07c2239c9660f1a902e/README.md) could be read as covering all pairs of columns. The 96 counts cover only the 24 pairs with one question on each side. The [check](benchmarks/k46/test.mjs) includes a same-side counterexample. This clarification leaves the proof, computation and original result unchanged.

**2026-12-19 · Repository edition v1** — [Two papers and three result records](releases/2026-12-19/v1/results.json) as available in the [original public collection](https://math.hopperlabs.ai/results/). The edition number identifies this archived snapshot. Earlier edits to the original pages may predate this archive.

The [catalog](catalog.json) maps results to papers by PDF digest. Its paths for releases and proofs are relative to the repository root. The PDF paths and file checksums within a release are relative to that release. The public snapshot preserves its original MathGraph branding, links and filenames.

See [licensing and attribution](LICENSE.md) for permission to reuse HopperLabs code, proofs, papers and media.
