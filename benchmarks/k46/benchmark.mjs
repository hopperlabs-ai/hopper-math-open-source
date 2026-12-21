// Exact finite benchmark for the eight published groups. No solver or network.
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {groups, report} from '../../visualizations/k46/model.mjs';

const csv = readFileSync(new URL('../../releases/2026-12-19/v1/k46/counts.csv', import.meta.url), 'utf8');
export const target = csv.trim().split(/\r?\n/).slice(1).flatMap(line => line.split(',').slice(2).map(Number));
const indices = groups.map((_, i) => i);

// For fixed group sizes the only unknowns are the counts t_i of T=1.
// A sufficient key is total T=1 and the six overlaps T=1, Hj=1.
function key(vector) {
  const totals = Array(7).fill(0);
  for (const [i, count] of vector.entries()) {
    totals[0] += count;
    for (let j = 1; j <= 6; j++) totals[j] += count * Number(groups[i][0][3 + j]);
  }
  return totals;
}

function enumerate(ids, visit) {
  const v = groups.map(() => 0);
  function step(pos) {
    if (pos === ids.length) return visit(v);
    const i = ids[pos];
    for (let n = 0; n <= groups[i][1]; n++) {
      v[i] = n;
      step(pos + 1);
    }
  }
  step(0);
}

function expand(vector) {
  return groups.flatMap(([word, copies], i) =>
    Array.from({length: copies}, (_, k) => word.slice(0, 3) + Number(k < vector[i]) + word.slice(4)));
}

export function solve(split, counts = target) {
  if (counts.length !== 96 || counts.some(n => !Number.isInteger(n) || n < 0)) {
    throw new RangeError('Expected 96 nonnegative integer counts');
  }
  const goal = [counts[74] + counts[75], ...counts.slice(72).filter((_, i) => i % 4 === 3)];
  const witnesses = [];
  let signatures = 0;
  if (split === null) {
    enumerate(indices, v => {
      signatures++;
      if (key(v).every((c, i) => c === goal[i])) witnesses.push([...v]);
    });
  } else {
    if (!split.length || split.length >= indices.length || new Set(split).size !== split.length ||
        split.some(i => !indices.includes(i))) throw new RangeError('Invalid partition');
    const left = new Map();
    enumerate(split, v => {
      signatures++;
      const k = key(v).join(',');
      if (!left.has(k)) left.set(k, []);
      left.get(k).push([...v]);
    });
    enumerate(indices.filter(i => !split.includes(i)), v => {
      signatures++;
      const need = key(v).map((c, i) => goal[i] - c).join(',');
      for (const other of left.get(need) ?? []) witnesses.push(other.map((n, i) => n + v[i]));
    });
  }
  // The key is a filter. Check all four cells of every pair before accepting a table.
  const exact = witnesses.filter(v => report(expand(v)).every((c, i) => c === counts[i]));
  return {signatures, witnesses: exact.sort()};
}

export function benchmark() {
  return {
    schema: 'hopper-math.k46-splits.v1',
    exhaustive: solve(null),
    firstFour: solve([0, 1, 2, 3]),
    balanced: solve([0, 2, 4, 5]),
  };
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  console.log(JSON.stringify(benchmark(), null, 2));
}
