/**
 * One proof, two derivations · HopperLabs · MIT
 *
 * Source and credit — HopperLabs, When pair counts force a large move,
 * 19 December 2026, K(4,6), Lean 4.35.0. AI-assisted proof revision.
 * https://github.com/hopperlabs-ai/hopper-math-open-source/blob/0d52df9a7ed1edc6577d50637dca5483bbc9eba9/proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean#L88-L98
 *
 * The original splits on 24 ≤ D and derives a contradiction via omega.
 * The revision supplies the obstruction lemma directly to
 * Nat.le_of_not_gt. For a move of size D < 24, rewriting the table length
 * makes that obstruction immediately applicable. The converse exhibits the
 * very same move. No change of theorem, imports, hypotheses or examples.
 *
 * Source metric only. Count the nonblank lines of the proof body, excluding
 * the declaration. No claim about elapsed time, proof term size or novelty.
 *
 * From the repository root, use Node.js 22+.
 *
 *   node benchmarks/k46/candidate.mjs              # show both proofs
 *   node benchmarks/k46/candidate.mjs --source     # emit the revised Lean file
 *
 * For a compiler replay, verify the public files first with
 * python3 tools/verify.py. With Lean 4.35.0 installed, run the following
 * from proofs/2026-12-19/v1/k46 in a fresh checkout or build workspace.
 *
 *   set -e
 *   out=$(mktemp -d)
 *   lean --version
 *   shasum -a 256 -c sources.sha256
 *   for m in SurveyAffine SurveyFlow SurveyBits SurveyMarkers SurveyFace SurveyCube
 *   do
 *     LEAN_PATH="$out" lean -o "$out/$m.olean" "$m.lean"
 *   done
 *   LEAN_PATH="$out" lean SurveyCubeFibre.lean
 *   node ../../../../benchmarks/k46/candidate.mjs --source > "$out/SurveyCubeFibre.lean"
 *   cp lean-toolchain "$out/"
 *   (cd "$out" && LEAN_PATH=. lean SurveyCubeFibre.lean)
 *
 * Verification on 2026-12-21 used Lean 4.35.0, commit
 * eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Both source files compiled.
 * Both #print axioms reports listed [propext, Classical.choice, Quot.sound]
 * for primitive, edges, fibre, threshold and separated in the namespace
 * SurveyAffine.Bipartite.Cube. The original source is never overwritten.
 */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const file = new URL('../../proofs/2026-12-19/v1/k46/SurveyCubeFibre.lean', import.meta.url);
const original = readFileSync(file, 'utf8');
const digest = text => createHash('sha256').update(text).digest('hex');
assert.equal(digest(original), '124eb0129b4af8f07547a4320f53feebf97738e296d13aec05aa2f9482d9cacb');

const statement = 'theorem threshold (D : Nat) : Path D minus plus ↔ 24 ≤ D := by';
const before = `  constructor
  · intro path
    by_cases e : 24 ≤ D
    · exact e
    have lt : D < minus.length := by rw [fibre.1]; omega
    exact (Marker.obstruction disjoint only D lt path).elim
  · intro enough
    apply Path.step Path.stay
    exact ⟨edges,minus,plus,[],by rw [fibre.1]; exact enough,
      by rw [fibre.2.1]; exact enough,by simp,by simp⟩`;
const after = `  constructor
  · intro path
    exact Nat.le_of_not_gt fun small =>
      Marker.obstruction disjoint only D (by rw [fibre.1]; exact small) path
  · intro enough
    exact Path.step Path.stay ⟨edges,minus,plus,[],by rw [fibre.1]; exact enough,
      by rw [fibre.2.1]; exact enough,by simp,by simp⟩`;

const lines = original.split('\n');
assert.equal(lines[87], statement);
assert.equal(lines.slice(88, 98).join('\n'), before);
const revised = [...lines.slice(0, 88), after, ...lines.slice(98)].join('\n');
assert.equal(digest(revised), '48d90bdb06e29aca4f78c04af10e9c91d7840e8e92fac6a977d8402abeca0659');

if (process.argv[2] === '--source') {
  process.stdout.write(revised);
} else {
  for (const [name, proof] of [['Original',before], ['Revision',after]]) {
    const n = proof.split('\n').filter(line => line.trim()).length;
    const chars = [...proof.replace(/\s/gu, '')].length;
    console.log(name, '·', n, 'body lines ·', chars, 'non-whitespace characters');
    console.log(statement + '\n' + proof + '\n');
  }
}
