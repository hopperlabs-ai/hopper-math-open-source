import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {groups, inspect, rows, report, size} from '../../visualizations/k46/model.mjs';
import * as published from '../../releases/2026-12-19/v1/k46/demo.mjs';
import {benchmark, solve, target} from './benchmark.mjs';

test('all 25 stops agree with the archived figure and the CSV endpoints', () => {
  assert.equal(size, 24);
  assert.equal(target.length, 96);
  assert.deepEqual(groups, published.groups.map(({a, copies}) => [a, copies]));
  assert.deepEqual(rows(24), published.groups.flatMap(g => Array(g.copies).fill(g.b)));
  assert.ok(!rows(24).some(word => rows(0).includes(word)));
  for (let n = 0; n <= size; n++) {
    const cells = report(rows(n));
    assert.deepEqual(cells, published.counts(n));
    assert.equal(cells.every((c,i) => c === target[i]), n === 0 || n === 24);
    for (let h = 1; h <= 6; h++) {
      const view = inspect(n,h);
      assert.equal(view.matched, cells.filter((c,i) => c === target[i]).length);
      assert.equal(view.pair[3], view.both.filter(Boolean).length);
      assert.deepEqual(view.pair, cells.slice(68+4*h,72+4*h));
      assert.equal(view.pair.reduce((a,b) => a+b), size);
    }
  }
  assert.throws(() => rows(1.5), RangeError);
  assert.throws(() => inspect(1,7), RangeError);
});

test('the report fixes only left-right pairs, while same-side answers may change', () => {
  const a = rows(0), b = rows(size);
  assert.deepEqual(report(a), report(b));
  const yesWithT = (table, column) => table.filter(row => row[column] === '1' && row[3] === '1').length;
  assert.deepEqual([0,1,2].map(i => [yesWithT(a,i),yesWithT(b,i)]), [[9,5],[3,5],[7,8]]);
});

test('both split searches agree with the exhaustive scan and the pinned record', () => {
  const result = benchmark();
  assert.deepEqual(result, JSON.parse(readFileSync(new URL('./baseline.json', import.meta.url))));
  const expected = [0, 1].map(bit => groups.map(([word,n]) => Number(word[3]) === bit ? n : 0)).sort();
  for (const run of [result.exhaustive, result.firstFour, result.balanced]) {
    assert.deepEqual(run.witnesses, expected);
  }
  assert.equal(result.exhaustive.signatures, 30240);
  assert.equal(result.firstFour.signatures, 80 + 378);
  assert.equal(result.balanced.signatures, 168 + 180);
});

test('the join works on intermediate targets and rejects a corrupted fixed cell', () => {
  for (const n of [1, 8, 19]) {
    const sample = published.counts(n);
    assert.deepEqual(solve([5,4,0,2], sample).witnesses, solve(null, sample).witnesses);
  }
  const bad = [...target];
  bad[0]++;
  assert.deepEqual(solve([0,2,4,5], bad).witnesses, []);
  assert.throws(() => solve([0,0]), RangeError);
  assert.throws(() => solve([8]), RangeError);
  assert.throws(() => solve(null, []), RangeError);
});
