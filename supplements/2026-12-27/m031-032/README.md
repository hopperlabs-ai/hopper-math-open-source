# Finite certificates for large moves and gaps in binary bipartite tables

27 December 2026 · HopperLabs Mathematics

[Paper M031–032](../../../releases/2026-12-21/v2/m031-032/paper.pdf) · [26-row paper](../../../releases/2026-12-21/v2/t26/paper.pdf) · [Upper-bound calculation](../m033/) · [Credit and original editions](../../../citations/2026-12-27/)

The original working paper names three files in its verification section. They were missing from its published directory. This supplement supplies the original [integer designs](designs.json), [checker](check.py) and [expected output](check.json). The mathematics in the accompanying source manuscript agrees with the published TeX from the first section to the manuscript status note. We also provide a second [26-row checker](verify-t26.py) written for this supplement. Both the work and this replay used substantial AI assistance.

Run these commands from this directory with Python 3.9 or newer. They use only the standard library and leave the files untouched.

```sh
python3 -IB check.py | diff -u check.json -
python3 -IB verify-t26.py
```

A successful first check produces no difference. The second checks all 1,024 full binary rows. The report fixes the sum of a nonnegative loss, which is zero in the two example tables. Exactly 16 row types have zero loss. The 96 reported cell counts on those columns have rank 15 over the rationals. The two tables differ by a vector with unit coordinates in both directions. Every other table would lie on their line, and integrality and nonnegativity permit only its two endpoints.

| Right vertices q | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Rows required by the displayed examples on K(4,q) | 26 | 40 | 54 | 66 | 78 | 88 | 98 | 106 | 112 |

The 26-row example is recorded under `six_right`. The first entry of `four_left.prefix_masses` is the earlier 24-row example, followed by the eight larger examples. These are lower bounds. The exact maximum over all q remains undetermined here.

The checker also verifies eight larger designs and the endpoint arithmetic for the three paired constructions on K(14,24), K(20,73) and K(28,105). The paper’s divisibility argument is needed to exclude intermediate union sizes. A successful replay does not establish the general asymptotics, the companion upper bound or priority.

The code falls under the [MIT license](../../../LICENSES/MIT.txt). See [licensing and exclusions](../../../LICENSE.md) for the accompanying material.
