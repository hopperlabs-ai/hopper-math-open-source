# Reproduce a result

## Four research studies · 21 December 2026

[Width](releases/2026-12-21/v1/width/) · [Annulus](releases/2026-12-21/v1/annulus/) · [Surface](releases/2026-12-21/v1/surface/) · [Entropy](releases/2026-12-21/v1/entropy/)

**One study.** Download `study.zip` in the relevant directory and extract it. Use its `START.md` for instructions and `exhibit/index.html` to run the complete interactive model offline. Its `SHA256SUMS` covers the extracted contents. Each result page has a separate checksum list covering the published downloads, including that archive.

**Whole checkout.** With Python 3.9 or newer, run the following in the repository root. The first command checks the file inventory of every edition without executing study code. The second also checks the four new archive layouts, metadata, links and declaration references. The third executes the four finite checks.

```sh
python3 -IB tools/verify.py
python3 -IB tools/verify-frontier.py
python3 -IB tools/verify-frontier.py --examples
```

The example programs are also available individually. They use only the standard library.

```sh
python3 -IB releases/2026-12-21/v1/width/check.py proofs/2026-12-21/v1/width/Width.lean
python3 -IB releases/2026-12-21/v1/annulus/check.py --table proofs/2026-12-21/v1/annulus/CheckedTable.lean
python3 -IB releases/2026-12-21/v1/surface/check.py
python3 -IB releases/2026-12-21/v1/entropy/check.py
python3 -IB releases/2026-12-21/v1/entropy/check.py 3/4 1/8 1/2 3 --fractions
```

| Study | Expected evidence | Scope |
| --- | --- | --- |
| Width | 655, 498 and 364 exclusions, seven scores | Reads numerical witness tables. Tests closure directly for the short cases. |
| Annulus | 1,029 ranks and four rejected corruptions | Finite arithmetic. The limiting and analytic arguments need the accompanying proof. |
| Surface | 16 spherical examples, 120 vertices and 148 edges per periodic tile | Finite incidences, cycles and correction counts. The general sharpness result needs the proof. |
| Entropy | 30411/50176 bits at the stated half cap | Rational enclosures for rational inputs and caps, with arity 2 through 64. |

### Replay the formal proof sources

The new studies use Lean 4.35.0 and Mathlib [56a005855ea17e0b0958f73ec801ae140b0a1679](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Use Git, Python 3.9+, a POSIX shell and [Elan](https://lean-lang.org/install/). Start with a clean workspace. Choose a fresh destination outside the repository for Mathlib. This is a large dependency. The scripts use a temporary working folder for generated modules.

```sh
elan toolchain install leanprover/lean4:v4.35.0
export MATHLIB_ROOT="$PWD/../mathlib4-hopper-20261221"
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB_ROOT"
git -C "$MATHLIB_ROOT" checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd "$MATHLIB_ROOT" && lake exe cache get)
for study in width annulus surface entropy
do
  sh "proofs/2026-12-21/v1/$study/build.sh" || exit 1
done
```

Use `lake build Mathlib` in the Mathlib checkout if the cache is unavailable. A dependency checkout inside a larger Lake project may keep packages beside Mathlib. In that layout set `LAKE_PACKAGES` to the directory containing the sibling checkouts. Verify trusted dependency sources separately. The script checks the Git revision and the study input hashes. It assumes the Mathlib build corresponds to its revision.

Each script first requires rejection of a false control, then checks the included source hashes, compiles in dependency order, inspects the axiom reports and invokes `leanchecker` for each module. Only `propext`, `Classical.choice` and `Quot.sound` are accepted. Expect 1,129, 1,467, 919 and 262 named declarations respectively. These figures count supporting lemmas too. The [record](releases/2026-12-21/v1/results.json) links the headline declarations. Kernel replay does not verify physical analogies, prose, priority or external peer review.

### Regenerate the papers and movies

Each `paper.tex` is standalone. Run `tectonic paper.tex` in a working copy. For the silent explanatory films, start in the extracted `study.zip` folder with Node.js 22+, Chromium through Playwright and FFmpeg with libx264.

```sh
npm install --no-save playwright
npx playwright install chromium
node render.mjs . rendered --samples
node render.mjs . film-output
```

The first rendering command makes a still from each chapter. The second samples the interactive model at 24 frames per second and writes the film, poster and WebVTT captions. Rendering depends on local fonts, browser, graphics drivers and encoder. Different renderings or TeX distributions need not produce identical bytes. The checksums identify the published files.

## Binary graph models · 19 December 2026

The 19 December 2026 edition contains the [public snapshot](releases/2026-12-19/v1/) and the [unpacked proof sources](proofs/2026-12-19/v1/). Run commands from the repository root. The original result folders retain identical copies of the shared PDF and checks script so every published checksum file still works independently.

### 1. Check the files

```sh
python3 tools/verify.py
```

Python 3.9 or later needs only the standard library for this check. It compares each release with [catalog.json](catalog.json), the original manifest and per-result checksums, then compares each browsable Lean file byte for byte with its archive. It also checks the mapping between papers and results. A pass establishes file consistency. Establish authenticity separately by comparing the commit or manifest digest with a trusted record.

### 2. Try the examples

The complete graph example uses exact rational arithmetic and the Python standard library.

```sh
python3 releases/2026-12-19/v1/complete-graph/growth.py
```

Look for six sets of matching counts and disjoint rows. This checks the two constructed tables. To exclude additional tables, see the proof.

The pair-count examples use the external Python package `z3-solver`. These published scripts do not specify a package version. Record the installed version with your results. Use ordinary Python execution so assertions stay enabled.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install z3-solver
.venv/bin/python -m pip show z3-solver
.venv/bin/python releases/2026-12-19/v1/k46/checks.py
.venv/bin/python releases/2026-12-19/v1/k46/k46.py
```

The first script checks an integer argument and two small examples. It appears alongside both results. The second should report two solutions, 24 rows in each, no shared row and agreement between both enumerations. The [CSV](releases/2026-12-19/v1/k46/counts.csv) lists four counts for each of 24 pairs.

### 3. Replay the formal statements

Install [Lean 4.35.0](https://lean-lang.org/install/) and ensure `shasum` is on your path. Each result has a pinned toolchain and a self-contained build script. Mathlib is unnecessary. The scripts remove their local `.out` directory, so use a fresh copy of each result and avoid concurrent runs in the same directory.

```sh
(cd proofs/2026-12-19/v1/k46 && sh build.sh)
(cd proofs/2026-12-19/v1/k3q && sh build.sh)
(cd proofs/2026-12-19/v1/complete-graph && sh build.sh)
```

Confirm the compiler version, inspect the reported axioms and check for successful exit. Compare the exact theorem statements with the [release record](releases/2026-12-19/v1/results.json). The recorded axioms are `propext`, `Classical.choice` and `Quot.sound`. Additional lemmas in the archives can fall outside the announced results.

## Trace a pair of clubs

Download the [one-file viewer](visualizations/four-sets/index.html) and open it in a browser. Pick AB, then BC. Each pair should have a single common member in both tables, even though the tables have different numbers of participants.

Run the [independent six-person check](research/2026-12-21/check.py) with Python 3.9 or later. It enumerates compatible membership patterns up to row order. The possible numbers of participants are four and six.

```sh
python3 research/2026-12-21/check.py
```
