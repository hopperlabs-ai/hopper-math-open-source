# Which job comes first? · Interactive model 1.0.1

[Run the tour](https://math.hopperlabs.ai/results/width/#try) · [Download the complete study](study.zip) · [Download just the exhibit](exhibit.zip) · [Inspect the change](scene.js)

**21 December 2026 UTC.** A browser can give the first animation frame a timestamp a few milliseconds earlier than the click that started the tour. The [first version](../../../releases/2026-12-21/v1/width/) could then try to load chapter −1. This version treats the elapsed time as zero until the browser clock reaches the start time. The six chapters, scheduling examples, paper, Lean source, numerical checker, film and attribution are unchanged.

Unzip either download and open `exhibit/index.html` inside the extracted folder. To reproduce the example by hand, choose five jobs and compare X1 with Y1. There are eight legal schedules. X1 comes first in five, Y1 in three. The alternate route button changes the schedule while keeping both counts fixed.

## Check the update

From the repository root, run the checks with Python 3.9+ and a recent Node.js release.

```sh
python3 -IB tools/verify-frontier.py
node --test visualizations/width/v1.0.1/test.mjs
```

The first command verifies the [original study](../../../releases/2026-12-21/v1/width/) and compares both updated archives with their originals, file by file. Only the timing correction and the corresponding checksums may differ. The second command simulates a frame 12 milliseconds before the click with and without reduced motion, advances through all six chapters and restarts the tour.

The [catalog](../../../catalog.json) lists these four files under `visualizationUpdates`. To check every download together, start with a copy of the original width folder and replace `scene.js`, `study.zip`, `exhibit.zip` and `SHA256SUMS` with the four files here. Run `shasum -a 256 -c SHA256SUMS` in that copy. The [public study page](https://math.hopperlabs.ai/results/width/#downloads) serves this combination.

[MIT for code and proofs, CC BY 4.0 for the paper and media](../../../LICENSE.md).
