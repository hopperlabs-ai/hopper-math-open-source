// The six-row example on K(3,3). Words are A B C | A' B' D. The two tables are the whole fibre.
export const one = ["000001", "001000", "010010", "100100", "100100", "111111"];
export const two = ["000000", "000000", "011011", "100101", "101100", "110110"];

/** The table after the first n rows of table 1 have been replaced by rows of table 2. */
export const mixed = (n) => two.slice(0, n).concat(one.slice(n));

/** Pair counts on the 9 left-right pairs of K(3,3), four cells each. */
export function counts(rows) {
  const out = new Array(36).fill(0);
  for (const w of rows) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) out[12 * i + 4 * j + 2 * Number(w[i]) + Number(w[3 + j])]++;
  return out;
}
export const used = (rows) => rows.filter((w) => w.includes("1")).length;

const target = counts(one);
const el = (id) => document.getElementById(id);
if (typeof document !== "undefined" && el("demo")) start();

function start() {
  const slider = el("n"), qs = el("q");
  const pad = (w, q) => `${w.slice(0, 3)} ${w.slice(3)}${"0".repeat(q - 3)}`;
  function graph(q) {
    const lx = 70, rx = 310, ly = (i) => 45 + 40 * i, ry = (j) => (q === 3 ? 45 + 40 * j : j < 3 ? 18 + 28 * j : 96 + (j - 3) * Math.min(12, 68 / Math.max(1, q - 4)));
    let svg = "";
    for (let i = 0; i < 3; i++) for (let j = 0; j < q; j++)
      svg += `<line x1="${lx}" y1="${ly(i)}" x2="${rx}" y2="${ry(j)}" stroke="${j < 3 ? "#5f8fa3" : "#2c4a58"}" stroke-width="${j < 3 ? 1.2 : 0.8}"/>`;
    ["A", "B", "C"].forEach((name, i) => { svg += `<circle cx="${lx}" cy="${ly(i)}" r="13" fill="#62dfcc"/><text x="${lx}" y="${ly(i) + 4.5}" text-anchor="middle" font-size="13" font-weight="600" fill="#0d2836">${name}</text>`; });
    for (let j = 0; j < q; j++) {
      const name = ["A′", "B′", "D"][j] ?? "";
      svg += `<circle cx="${rx}" cy="${ry(j)}" r="${j < 3 ? 13 : 4}" fill="${j < 3 ? "#ffc270" : "#4b6b7a"}"/>` +
        (name ? `<text x="${rx}" y="${ry(j) + 4.5}" text-anchor="middle" font-size="13" font-weight="600" fill="#0d2836">${name}</text>` : "");
    }
    el("graph").innerHTML = svg;
  }
  function draw() {
    const n = Number(slider.value), q = Number(qs.value), rows = mixed(n), now = counts(rows);
    const ok = now.filter((v, k) => v === target[k]).length;
    // every added right vertex is zero in every row, so its 12 counts always agree
    const total = 12 * q, same = ok + 12 * (q - 3);
    el("num").textContent = `${n} of 6`;
    el("qn").textContent = String(q);
    el("match").textContent = `${same} / ${total}`;
    el("used").textContent = String(used(rows));
    const verdict = el("verdict");
    verdict.dataset.ok = String(ok === 36);
    verdict.textContent = n === 0 ? "Table 1." : n === 6 ? "Table 2. All six rows changed and every count is back."
      : `Not a table with this report: ${36 - ok} counts are off.`;
    el("one").innerHTML = one.map((w) => `<span>${pad(w, q)}</span>`).join("");
    el("now").innerHTML = rows.map((w, k) => `<span class="${k < n ? (w.includes("1") ? "swap" : "blank") : ""}">${pad(w, q)}</span>`).join("");
    document.querySelectorAll("#demo button[data-n]").forEach((b) => b.setAttribute("aria-pressed", String(Number(b.dataset.n) === n)));
    graph(q);
  }
  slider.addEventListener("input", draw);
  qs.addEventListener("input", draw);
  document.querySelectorAll("#demo button[data-n]").forEach((b) => b.addEventListener("click", () => { slider.value = b.dataset.n; draw(); }));
  draw();
}
