#!/bin/sh
# Needs Lean 4.35.0 (https://lean-lang.org/install). No other dependency.
# Each file is compiled in dependency order; any error stops the run.
# In the sources a survey is one position (one bit), a site is a row and the frame is the number of rows.
set -eu
LEAN="${LEAN:-lean}"
"$LEAN" --version
shasum -a 256 -c sources.sha256
rm -rf .out; mkdir .out
for m in SurveyAffine SurveyFlow SurveyBits SurveyLift SurveyStages SurveyCircuit SurveyCircuitMatrix SurveyBlocks SurveyAffineChecks; do
  echo "== $m"
  LEAN_PATH=.out "$LEAN" -o ".out/$m.olean" "$m.lean"
done
rm -rf .out
echo ALL-OK
