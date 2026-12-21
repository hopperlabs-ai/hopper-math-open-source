// Public 19 Dec 2026 example. See releases/2026-12-19/v1/k46/demo.mjs.
// A word is X,Y,Z,T,H1,...,H6. A row switch complements T alone.
export const groups = [
  ['0000000000', 1], ['1001010001', 4], ['0101110010', 1], ['1100111001', 3],
  ['0010000011', 6], ['1011001011', 5], ['0111100111', 2], ['1110011111', 2],
];
const words = groups.flatMap(([word, copies]) => Array(copies).fill(word));
export const size = words.length;

export function rows(n) {
  if (!Number.isInteger(n) || n < 0 || n > size) throw new RangeError('Switch count outside 0…24');
  return words.map((word, i) => i < n ? word.slice(0, 3) + (1 - Number(word[3])) + word.slice(4) : word);
}

// Four cells per cross pair, in CSV order 00, 01, 10, 11.
export function report(table) {
  const cells = Array(96).fill(0);
  for (const word of table) {
    for (let i = 0; i < 4; i++) {
      const base = 24 * i + 2 * Number(word[i]);
      for (let j = 0; j < 6; j++) cells[base + j * 4 + Number(word[4 + j])]++;
    }
  }
  return cells;
}

export const reference = report(words);
export function inspect(n, h) {
  if (!Number.isInteger(h) || h < 1 || h > 6) throw new RangeError('H outside 1…6');
  const table = rows(n);
  const counts = report(table);
  const index = 72 + 4 * (h - 1);
  return {
    table,
    matched: counts.filter((value, i) => value === reference[i]).length,
    pair: counts.slice(index, index + 4),
    target: reference.slice(index, index + 4),
    both: table.map(word => word[3] === '1' && word[3 + h] === '1'),
  };
}
