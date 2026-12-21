#!/bin/sh
# Needs Lean 4.35.0 (https://lean-lang.org/install). No other dependency.
# Each file is compiled in dependency order; any error stops the run.
# In the sources a survey is one position (one bit), a site is a row and the frame is the number of rows.
# Start at SurveyThreeExact.lean for K(3,q), SurveyCoverSharp.lean and CoverBound.lean
# for a general graph with a vertex cover of at most three.
set -eu
LEAN="${LEAN:-lean}"
"$LEAN" --version
shasum -a 256 -c sources.sha256
rm -rf .out; mkdir .out
for m in SurveyAffine SurveyFlow SurveyBits SurveyThree SurveyThreeEdge SurveyThreeRemoval SurveyThreeBands SurveyThreeTests SurveyThreeAmounts SurveyCoverModel SurveyThreeCounts SurveyThreeSwap SurveyThreeRealize SurveyThreeColumns SurveyThreeLift SurveyThreeGapLift SurveyCoverRoute SurveyCoverGraph SurveyCoverEncode SurveyCoverDecode SurveyWidth SurveyLift SurveyMarkers SurveyGrayCode SurveyGrayCounts SurveyGrayEdges SurveyGrayFibre SurveyThreeLower SurveyCoverMinor SurveyCoverObstruction SurveyCoverDegree SurveyCoverSquare SurveyCoverProper SurveyThreeLayers SurveyThreeInterval SurveyThreeBounds SurveyThreeLayerFill SurveyCoverInside SurveyThreeLocal SurveyCoverConformal SurveyCoverEmpty SurveyCoverResidual SurveyThreeDrop SurveyCoverRemoval SurveyThreeReady SurveyCoverPeel SurveyCoverContract SurveyCoverLocal SurveyCoverColumns SurveyThreeLattice SurveyThreeSelect SurveyThreeAdvance SurveyThreeWalk SurveyCoverWalk SurveyCoverThree SurveyCoverUnion SurveyCoverSharp SurveyCoverK4Example SurveyCoverControls SurveyThreeGapRoute SurveyThreePeel SurveyThreeGlue SurveyThreeProfile SurveyThreeExact SurveyThreeGapRefine SurveyTransferStep SurveyThreeGap SurveyThreeGapLiftSharp CoverBound; do
  echo "== $m"
  LEAN_PATH=.out "$LEAN" -o ".out/$m.olean" "$m.lean"
done
rm -rf .out
echo ALL-OK
