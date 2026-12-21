# Reproduce a result

The December 2026 edition contains the [public snapshot](releases/2026-12-19/v1/) and the [unpacked proof sources](proofs/2026-12-19/v1/). Run commands from the repository root. The original result folders retain identical copies of the shared PDF and checks script so every published checksum file still works independently.

## 1. Check the files

```sh
python3 tools/verify.py
```

Python 3.9 or later needs only the standard library for this check. It compares each release with [catalog.json](catalog.json), the original manifest and per-result checksums, then compares each browsable Lean file byte for byte with its archive. It also checks the mapping between papers and results. A pass establishes file consistency. Establish authenticity separately by comparing the commit or manifest digest with a trusted record.

## 2. Try the examples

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

## 3. Replay the formal statements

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
