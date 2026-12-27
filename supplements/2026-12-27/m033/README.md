# Four-bit arithmetic for the uniform Markov bound

27 December 2026 · HopperLabs Mathematics

[Read M033](../../../releases/2026-12-21/v2/m033/paper.pdf) · [Inspect the proof](../../../releases/2026-12-21/v2/m033/paper.tex) · [Check the lower examples](../m031-032/)

The last section of the published paper cites [check.py](check.py) and [check.json](check.json). This supplement supplies those two files from the original review materials. The mathematical sections match the published TeX. The original edition is unchanged.

Run `python3 -IB check.py | diff -u check.json -` in this directory with Python 3.9 or newer. It uses the standard library. A successful run prints no difference.

The matrix has one column for each binary word of length four, with a leading 1. The program examines all 4,368 five-column sets and all 1,820 four-column sets.

| Computation | Result |
| --- | --- |
| Counts at absolute determinant 0, 1, 2, 3 | 1,360 · 2,672 · 320 · 16 |
| Least common multiple of inverse denominators | 6 |
| Counts at squared cofactor norm 0, 8, 16, 32 | 100 · 1,120 · 480 · 120 |
| Resulting ceiling for every binary K(4,q) in M033 | 75,165,762,896 |

The ceiling follows from the paper’s lifting and cone arguments together with this arithmetic. The program does not prove those arguments or determine the exact width. The paper and this replay used AI assistance. See [credit](../../../citations/2026-12-27/) and the [MIT license for the code](../../../LICENSES/MIT.txt).
