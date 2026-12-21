# A finite search for two survey tables

[Interactive model](https://math.hopperlabs.ai/observatory/k46/) · [Input counts](../../releases/2026-12-19/v1/k46/counts.csv) · [Code](benchmark.mjs) · [Expected output](baseline.json) · [Propose an improvement](../../CONTRIBUTING.md)

The [paper](../../releases/2026-12-19/v1/k46/paper.pdf) asks how many rows a move can be forced to replace. Here we isolate a smaller computational task. **Given eight fixed groups and their sizes, recover every assignment of T counts that fits the public report.**

Run from the repository root with Node.js 22 or newer. Only Node built-ins and the public checkout are needed.

```sh
node benchmarks/k46/benchmark.mjs
node --test benchmarks/k46/test.mjs
```

## Count the work

Each group shares the same nine bits other than T. If a group has size m, the number of yes answers to T can be any integer from 0 through m. The published sizes are 1, 4, 1, 3, 6, 5, 2, 2. The full grid therefore contains 2 × 5 × 2 × 4 × 7 × 6 × 3 × 3 = 30,240 candidates.

A **signature** counts yes answers to T and its six overlaps with H1 through H6. A split search stores signatures for one side, then looks up the missing contribution for each choice on the other. It retains every match in each bucket and recomputes the complete 96-cell report before accepting a candidate.

| Search | Group indices on the stored side, starting at zero | Signatures computed | Matching tables |
| --- | --- | ---: | ---: |
| Exhaustive | All eight together | 30,240 | 2 |
| Split in input order | 0, 1, 2, 3 | 80 + 378 = 458 | 2 |
| Balanced split | 0, 2, 4, 5 | 168 + 180 = 348 | 2 |

Each count is one evaluation of the seven-integer signature, including partial assignments. Hash lookups, storage, arithmetic cost and final checks are excluded. A balanced split stores more partial assignments than the input-order split. Timing and memory improvements require separate measurements.

The two solutions in published group order are `[0,4,1,0,0,5,2,0]` and `[1,0,0,3,6,0,0,2]`. They agree on every count and share no row. The test also checks intermediate targets and a deliberately damaged report.

## Scope

The benchmark fixes nine bits per group and the group sizes before enumeration. The [group model](../../visualizations/k46/model.mjs) comes from the published example. Showing that every possible table falls within this model takes additional reasoning. See the [proof of the full result](../../proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean#L84) or the [independent enumeration](../../releases/2026-12-19/v1/k46/k46.py).

The metric describes this instance only. Reducing the work to find the tables leaves the mathematical bound of at least 24 unchanged.
