# Four, six, never five

Download [index.html](index.html) and open it locally. The figure works offline in one file. Select a pair of clubs or use Tab and the arrow keys. The rings mark the one card shared by that pair in each roster. Card numbers belong to their own roster.

Each row uses four bits in A, B, C, D order. The two arrays in the HTML copy [the six-person example](../../research/2026-12-21/catalog.json) in source order. The figure displays the smaller union first. It computes club sizes, the selected intersection and the total number of participants from those rows. The explanation below the figure rules out five participants.

For an independent enumeration, run this from the repository root with Python 3.9+.

```sh
python3 research/2026-12-21/check.py
```

[Read the argument](../../research/2026-12-21/) · [Original rosters](../../proofs/2026-12-19/v1/k3q/SurveyThreeLower.lean#L15-L25) · [Only two tables up to reordering](../../proofs/2026-12-19/v1/k3q/SurveyThreeLower.lean#L70-L73)

HopperLabs · 21 December 2026 · AI-assisted illustration of the 19 December release. [MIT code and CC BY 4.0 exposition](../../LICENSE.md)
