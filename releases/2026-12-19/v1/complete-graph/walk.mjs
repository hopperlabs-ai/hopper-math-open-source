// Walkthrough of the complete-graph construction, drawn for d = 8.
// The data helpers are pure and exported. The page code runs only when a document is present.
import { construction, log2big } from "./demo.mjs";

/** Sylvester Hadamard matrix of order d (a power of two), entries 1 and -1. */
export function sylvester(d) {
  let H = [[1]];
  while (H.length < d) H = [...H.map((r) => [...r, ...r]), ...H.map((r) => [...r, ...r.map((x) => -x)])];
  return H;
}
/** Plus sets of the d - 1 non-constant rows, in row order. The first is A*, the others are A_0 .. A_{d-3}. */
export function plusSets(d) {
  return sylvester(d).slice(1).map((row) => row.flatMap((x, j) => (x === 1 ? [j] : [])));
}
export const meet = (a, b) => a.filter((j) => b.includes(j));
/** The weights x_0 .. x_{d-3} of the solution with x_0 = 1. Each is d/4 times the one before. */
export function stageWeights(d) {
  return Array.from({ length: d - 2 }, (_, i) => (d / 4) ** i);
}
/** The 2d column names of one stage. */
export function stageColumns(d) {
  return [...Array.from({ length: d - 2 }, (_, i) => `x${i}`), ...Array.from({ length: d }, (_, j) => `y${j}`), "w", "u"];
}
/** The 2d - 2 zero-sum equations of one stage, each as a list of column names. */
export function stageEquations(d) {
  const [star, ...A] = plusSets(d), eqs = [];
  for (let j = 0; j < d; j++) eqs.push([`y${j}`, ...A.flatMap((set, i) => (set.includes(j) ? [`x${i}`] : []))]);
  eqs.push(["w", ...star.map((j) => `y${j}`)]);
  for (let i = 0; i < d - 3; i++) eqs.push([`x${i + 1}`, "w", ...A[i].map((j) => `y${j}`)]);
  return eqs;
}
/** The integer solution of one stage with x_0 = 1, as an object from column name to weight. */
export function stageSolution(d) {
  const b = d / 4, A = plusSets(d).slice(1), x = stageWeights(d), S = x.reduce((s, v) => s + v, 0), v = {};
  x.forEach((value, i) => { v[`x${i}`] = value; });
  for (let j = 0; j < d; j++) v[`y${j}`] = -A.reduce((s, set, i) => s + (set.includes(j) ? x[i] : 0), 0);
  v.w = b * S;
  v.u = (b - 1) * S;
  return v;
}
/** The binary vector of a stage column: which of the 2d - 2 equations it appears in. */
export function columnVector(d, name) {
  return stageEquations(d).map((eq) => (eq.includes(name) ? 1 : 0));
}
/** The vector of connector b_l in a chain. Even connectors carry the vector of x_0, odd ones that of x_{d-3}. */
export function connectorVector(d, l) {
  return columnVector(d, l % 2 === 0 ? "x0" : `x${d - 3}`);
}
/** Connector entries of the chain of L stages: stage l has input k and output k h, with k = (-h)^l. */
export function chain(d, L) {
  const h = stageWeights(d)[d - 3], stages = [];
  for (let l = 0, k = 1; l < L; l++, k *= -h) stages.push({ stage: l, input: k, output: k * h });
  return { h, stages, star: { first: -stages[0].input, last: -stages[L - 1].output }, corner: Math.abs(stages[L - 1].output) };
}
/** Positions of a word: row markers, column markers, the tag T and the copies Z. */
export function positions(d, L) {
  const p = { rows: L + 1, columns: L + 1 + 2 * (2 * d - 2), tag: 1, copies: 2 * d - 2 };
  return { ...p, total: p.rows + p.columns + p.tag + p.copies };
}
/** The word P(r, b_l, t) for stage row r and connector b_l, split into its four groups. */
export function word(d, L, r, l, t) {
  const p = positions(d, L), hot = (n, k) => Array.from({ length: n }, (_, i) => (i === k ? 1 : 0));
  return { rows: hot(p.rows, r), columns: hot(p.columns, l), tag: t, copies: connectorVector(d, l).map((bit) => t * bit) };
}
/** Sizes for L stages: positions, exact rows per table, its base-two logarithm and its ratio to 2^m. */
export function outcome(d, L) {
  const c = construction(d, L);
  return { m: c.m, rows: c.rows, log2: log2big(c.rows), ratio: Number((c.rows * 100n) / 2n ** BigInt(c.m)) / 100 };
}

const SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹", SUB = "₀₁₂₃₄₅₆₇₈₉";
const digits = (n, set) => String(n).replace(/\d/g, (c) => set[Number(c)]);
const sup = (n) => digits(n, SUP), sub = (n) => digits(n, SUB);
const D = 8, CHAIN = 3, STAGES = 16;

/** The five steps: a plain title and the caption. The captions are the transcript. */
export function steps() {
  const sets = plusSets(D), x = stageWeights(D), h = x[D - 3], end = outcome(D, STAGES);
  return [
    { title: `Sign matrix of order ${D}`,
      caption: `Every row after the first has plus signs in ${sets[0].length} places. Any two of these rows share exactly ${meet(sets[0], sets[1]).length}.` },
    { title: "One stage",
      caption: `Six weights, each forced to be twice the one before. In goes ${x[0]}, out comes ${h}.` },
    { title: "Three stages in a chain",
      caption: `Stages share a connector column, so the factor is ${h}, then ${h}${sup(2)}, then ${h}${sup(3)}. One extra row balances the other columns. Each stage costs two more positions.` },
    { title: "One cell as a binary word",
      caption: "A cell becomes a word: one row marker, one column marker, the tag bit T, and copies of T on that column’s vector. The two tables are the same words with T flipped. Pair counts force every competing table into this shape." },
    { title: "Sixteen stages",
      caption: `Sixteen stages give ${end.m} positions and exactly two tables with no shared row. Each has about 2${sup(Math.round(end.log2))} rows, exactly ${end.rows.toLocaleString("en-US")}, against 2${sup(end.m)}.` },
  ];
}

/* ---------- drawing ---------- */

const W = 560, H = 320, TEAL = "#62dfcc", AMBER = "#ffc270", CELL = "#183b4b";
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const minus = (n) => (n < 0 ? `−${-n}` : String(n));
/** Escaped HTML of a caption, with superscript digits set as <sup>. */
export const markup = (s) => esc(s).replace(/[⁰¹²³⁴-⁹]+/g, (run) => `<sup>${[...run].map((c) => SUP.indexOf(c)).join("")}</sup>`);
function tx(x, y, s, o = {}) {
  return `<text x="${x}" y="${y}" font-size="${o.size ?? 18}"${o.cls ? ` class="${o.cls}"` : ""}${o.anchor ? ` text-anchor="${o.anchor}"` : ""}${o.extra ?? ""}>${o.raw ? s : esc(s)}</text>`;
}
function box(x, y, w, h, o = {}) {
  return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${o.rx ?? 6}" fill="${o.fill ?? CELL}"${o.stroke ? ` stroke="${o.stroke}" stroke-width="${o.sw ?? 2}"` : ""}${o.cls ? ` class="${o.cls}"` : ""}/>`;
}

function sceneMatrix() {
  const M = sylvester(D), sets = plusSets(D), A = sets[0], B = sets[1], both = meet(A, B);
  const c = 33, x0 = 36, y0 = 34, cx = (j) => x0 + j * c + c / 2, by = (i) => y0 + i * c + c / 2 + 7;
  let s = "";
  for (let j = 0; j < D; j++) s += tx(cx(j), 24, j, { size: 17, cls: "mu", anchor: "middle" });
  for (let i = 0; i < D; i++) s += tx(17, by(i) - 1, i, { size: 17, cls: "mu", anchor: "middle" });
  s += box(x0 - 2, y0 - 2, D * c + 4, D * c + 4, { rx: 10, fill: "#11303f" });
  M.forEach((row, i) => row.forEach((v, j) => {
    s += tx(cx(j), by(i), v === 1 ? "+" : "−", { size: 22, anchor: "middle", cls: i === 0 ? "dim" : v === 1 ? "" : "dim" });
  }));
  const chips = (i, set, fill, cls) => `<g class="${cls}">${set.map((j) =>
    box(x0 + j * c + 3, y0 + i * c + 3, c - 6, c - 6, { fill }) + tx(cx(j), by(i), "+", { size: 22, anchor: "middle", cls: "dk b" })).join("")}</g>`;
  s += chips(1, A, TEAL, "t1") + chips(2, B, AMBER, "t2");
  s += `<g class="t3">${both.map((j) => box(x0 + j * c, y0 + c, c, 2 * c, { rx: 8, fill: "none", stroke: "#ffffff", sw: 2.5 })).join("")}</g>`;
  const X = 326;
  s += `<g class="t1">${tx(X, 62, "ROW 1 · PLUS AT", { size: 17, cls: "te lab" })}${tx(X, 92, A.join(", "), { size: 24 })}</g>`;
  s += `<g class="t2">${tx(X, 142, "ROW 2 · PLUS AT", { size: 17, cls: "am lab" })}${tx(X, 172, B.join(", "), { size: 24 })}</g>`;
  s += `<g class="t3">${tx(X, 222, "IN BOTH", { size: 17, cls: "lab" })}${tx(X, 252, both.join(", "), { size: 24 })}</g>`;
  s += tx(X, 296, `d/2 = ${A.length}   d/4 = ${both.length}`, { size: 17, cls: "mu", extra: ' xml:space="preserve"' });
  return s;
}

function sceneStage() {
  const x = stageWeights(D), h = x[D - 3], step = 91.2, cx = (i) => 52 + i * step, base = 258, top = 150;
  let s = "";
  x.forEach((v, i) => {
    s += tx(cx(i), 26, `x${sub(i)}`, { size: 18, cls: "mu", anchor: "middle" });
    s += box(cx(i) - 32, 36, 64, 44, { rx: 8, stroke: i === 0 || i === x.length - 1 ? TEAL : "#2f5262", sw: 2 });
    s += tx(cx(i), 67, v, { size: 24, anchor: "middle", cls: "b" });
    if (i > 0) {
      const a = cx(i - 1) + 35, b = cx(i) - 35, m = (a + b) / 2;
      s += `<g class="g${i}"><path d="M${a} 66H${b - 1}M${b - 6} 61l6 5l-6 5" fill="none" stroke="${AMBER}" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>${tx(m, 54, "×2", { size: 17, cls: "am", anchor: "middle" })}</g>`;
    }
    const hgt = (v / h) * top;
    s += `<rect class="grow g${i}" x="${cx(i) - 22}" y="${(base - hgt).toFixed(1)}" width="44" height="${hgt.toFixed(1)}" rx="3" fill="${TEAL}"/>`;
  });
  s += `<path d="M20 ${base + 0.5}H540" stroke="#3d5a68" stroke-width="1"/>`;
  s += tx(cx(0), base + 24, "INPUT", { size: 17, cls: "te lab", anchor: "middle" }) + tx(cx(x.length - 1), base + 24, "OUTPUT", { size: 17, cls: "te lab", anchor: "middle" });
  s += tx(24, 138, "×2, five times", { size: 20, cls: "s mu" });
  s += tx(24, 176, `2${sup(x.length - 1)} = ${h}`, { size: 30, cls: "te b" });
  s += tx(W / 2, 310, `${2 * D} weights, ${2 * D - 1} equations, one line of solutions`, { size: 17, cls: "s mu", anchor: "middle" });
  return s;
}

function sceneChain() {
  const c = chain(D, CHAIN), pool = 2 * D - 2;
  const bx = (l) => 116 + l * 76, px = (k) => 432 + k * 84, ry = [62, 108, 154, 220], hh = 38;
  const cell = (cxv, y, w) => box(cxv - w / 2, y - hh / 2, w, hh, { rx: 7 });
  const val = (cxv, y, v) => tx(cxv, y + 7, minus(v), { size: 19, anchor: "middle", cls: v < 0 ? "am b" : "te b" });
  const bars = (cxv, y) => {
    let g = cell(cxv, y, 80);
    for (let k = 0; k < pool; k++) g += `<rect x="${(cxv - 37.5 + k * 5.4).toFixed(1)}" y="${y - 11}" width="3.4" height="22" rx="1" fill="#6f95a4"/>`;
    return g;
  };
  let s = "";
  for (let l = 0; l <= CHAIN; l++) s += tx(bx(l), 28, `b${sub(l)}`, { size: 18, cls: "mu", anchor: "middle" });
  s += tx(px(0), 28, "even pool", { size: 17, cls: "s mu", anchor: "middle" }) + tx(px(1), 28, "odd pool", { size: 17, cls: "s mu", anchor: "middle" });
  c.stages.forEach((st, l) => {
    let g = tx(8, ry[l] + 6, `stage ${l}`, { size: 17, cls: "s" });
    g += cell(bx(l), ry[l], 72) + val(bx(l), ry[l], st.input) + cell(bx(l + 1), ry[l], 72) + val(bx(l + 1), ry[l], st.output) + bars(px(l % 2), ry[l]);
    s += `<g class="r${l + 1}">${g}</g>`;
  });
  let g = `<path d="M8 187.5H552" stroke="#3d5a68" stroke-width="1" stroke-dasharray="3 4"/>` + tx(8, ry[3] + 6, "row ∗", { size: 17, cls: "s" });
  g += cell(bx(0), ry[3], 72) + val(bx(0), ry[3], c.star.first) + cell(bx(CHAIN), ry[3], 72) + val(bx(CHAIN), ry[3], c.star.last);
  for (let l = 1; l < CHAIN; l++) g += `<circle cx="${bx(l)}" cy="${ry[3]}" r="2.5" fill="#5f808e"/>`;
  g += bars(px(0), ry[3]) + bars(px(1), ry[3]);
  s += `<g class="t4">${g}</g>`;
  s += tx(W / 2, 270, `1 → ${c.h} → ${c.h}${sup(2)} → ${c.h}${sup(3)} = ${c.corner.toLocaleString("en-US")}`, { size: 20, cls: "te b", anchor: "middle" });
  s += tx(8, 304, `${pool} columns in each pool`, { size: 17, cls: "s mu" }) + tx(552, 304, "+1 row, +1 connector per stage", { size: 17, cls: "s mu", anchor: "end" });
  return s;
}

function sceneWord() {
  const p = positions(D, CHAIN), pitch = 10, gap = 10, cw = 8, ch = 26;
  const gx = [8];
  gx.push(gx[0] + p.rows * pitch + gap);
  gx.push(gx[1] + p.columns * pitch + gap);
  gx.push(gx[2] + p.tag * pitch + gap);
  const end = (k, n) => gx[k] + n * pitch - (pitch - cw);
  const strip = (y, w, on) => {
    const groups = [w.rows, w.columns, [w.tag], w.copies];
    let base = "", lit = "";
    groups.forEach((bits, k) => bits.forEach((bit, i) => {
      const x = gx[k] + i * pitch;
      base += `<rect x="${x}" y="${y}" width="${cw}" height="${ch}" rx="2" fill="${bit && k < 2 ? "#e9f3f5" : CELL}"/>`;
      if (bit && k >= 2) lit += `<rect x="${x}" y="${y}" width="${cw}" height="${ch}" rx="2" fill="${on}"/>`;
    }));
    return base + (lit ? `<g class="t2">${lit}</g>` : "");
  };
  const head = (k, n, label) => {
    const a = gx[k], b = end(k, n);
    return tx((a + b) / 2, 26, label, { size: 17, cls: "mu", anchor: "middle" }) + `<path d="M${a} 36H${b}" stroke="#5f808e" stroke-width="1.5"/>`;
  };
  const vec = connectorVector(D, 0);
  let s = head(0, p.rows, "row") + head(1, p.columns, "column") + head(2, p.tag, "T") + head(3, p.copies, "copies of T");
  s += tx(8, 70, "TABLE 1", { size: 17, cls: "te lab" }) + tx(end(3, p.copies), 70, "T = 0", { size: 17, cls: "te", anchor: "end" });
  s += strip(80, word(D, CHAIN, 0, 0, 0), TEAL);
  s += `<g class="t1">${tx(8, 146, "TABLE 2", { size: 17, cls: "am lab" })}${tx(end(3, p.copies), 146, "T = 1", { size: 17, cls: "am", anchor: "end" })}</g>`;
  s += `<g class="t1">${strip(156, word(D, CHAIN, 0, 0, 1), AMBER)}</g>`;
  s += `<g class="t3">${tx(gx[3] - 1, 204, vec.join(""), { size: 17, cls: "am", extra: ` textLength="${p.copies * pitch}" lengthAdjust="spacing"` })}${tx(end(3, p.copies), 228, `vector of b${sub(0)}`, { size: 17, cls: "s mu", anchor: "end" })}</g>`;
  s += tx(8, 204, `cell: stage 0, column b${sub(0)}`, { size: 17, cls: "s mu" });
  s += tx(W / 2, 268, "same markers in both tables, T and its copies flipped", { size: 17, cls: "s", anchor: "middle" });
  s += tx(W / 2, 304, `${p.rows} + ${p.columns} + ${p.tag} + ${p.copies} = ${p.total} positions`, { size: 18, cls: "te", anchor: "middle" });
  return s;
}

function sceneOutcome() {
  const o = outcome(D, STAGES), full = 528, small = full / o.ratio;
  let s = "";
  s += tx(16, 62, o.m, { size: 46, cls: "b" }) + tx(16, 90, "positions", { size: 17, cls: "s mu" });
  s += `<g class="t1">${tx(196, 62, "2", { size: 46, cls: "b" })}${tx(196, 90, "tables", { size: 17, cls: "s mu" })}${tx(196, 112, "no shared row", { size: 17, cls: "s mu" })}</g>`;
  s += `<g class="t2">${tx(368, 62, `≈ 2<tspan dy="-17" font-size="27">${Math.round(o.log2)}</tspan>`, { size: 46, cls: "b te", raw: true })}${tx(368, 90, "rows in each table", { size: 17, cls: "s mu" })}</g>`;
  s += `<g class="t2">${tx(16, 152, "EXACTLY", { size: 17, cls: "mu lab" })}${tx(16, 180, o.rows.toLocaleString("en-US"), { size: 19, cls: "b" })}</g>`;
  s += `<g class="t3">${tx(16, 226, `2${sup(o.m)}`, { size: 19, cls: "am b" })}${tx(62, 226, `rows, proposed as enough on K(${o.m},${o.m})`, { size: 17, cls: "s mu" })}`;
  s += `<rect x="16" y="236" width="${small.toFixed(2)}" height="18" fill="${AMBER}"/></g>`;
  s += `<g class="t4">${tx(16, 282, `about ${Math.round(o.ratio)} × 2${sup(o.m)}`, { size: 19, cls: "te b" })}${tx(200, 282, "rows in each table", { size: 17, cls: "s mu" })}`;
  s += `<rect class="wide" x="16" y="292" width="${full}" height="18" rx="2" fill="${TEAL}"/></g>`;
  return s;
}

const SCENES = [sceneMatrix, sceneStage, sceneChain, sceneWord, sceneOutcome];
const PERIOD = 6000;

function start(panel, list) {
  const all = steps(), n = all.length, pad = (k) => String(k).padStart(2, "0");
  const longest = all.reduce((a, b) => (b.caption.length > a.caption.length ? b : a)).caption;
  panel.classList.add("walk");
  panel.innerHTML =
    `<div class="walk-top"><span class="walk-mark"><i></i><i></i>MathGraph / K<span class="walk-lc">(m)</span></span><span class="walk-count"><span class="walk-sr">Step </span><b>${pad(1)}</b> / ${pad(n)}</span></div>` +
    `<p class="walk-title"></p>` +
    `<svg viewBox="0 0 ${W} ${H}" role="img">${SCENES.map((draw, k) => `<g class="scene" data-step="${k + 1}">${draw()}</g>`).join("")}</svg>` +
    `<div class="walk-capbox"><p class="walk-cap" aria-live="polite"></p><p class="walk-ghost" aria-hidden="true">${markup(longest)}</p></div>` +
    `<div class="walk-ctl"><button type="button" class="walk-prev">Previous</button><button type="button" class="walk-play">Play</button><button type="button" class="walk-next">Next</button>` +
    `<span class="walk-dots" aria-hidden="true">${all.map(() => "<i></i>").join("")}</span></div>` +
    `<div class="walk-bar" aria-hidden="true"><i></i></div>`;
  list.classList.add("walk-steps");
  list.innerHTML = all.map((st, k) => `<li><button type="button" data-step="${k + 1}"><b>${k + 1}</b><span><strong>${esc(st.title)}.</strong> ${markup(st.caption)}</span></button></li>`).join("");

  const q = (sel) => panel.querySelector(sel);
  const svg = q("svg"), title = q(".walk-title"), cap = q(".walk-cap"), count = q(".walk-count b"), bar = q(".walk-bar i");
  const prev = q(".walk-prev"), play = q(".walk-play"), next = q(".walk-next");
  const scenes = [...panel.querySelectorAll(".scene")], dots = [...panel.querySelectorAll(".walk-dots i")], lines = [...list.querySelectorAll("button")];
  const still = window.matchMedia("(prefers-reduced-motion: reduce)");
  let step = 0, playing = false, timer = 0;

  function show(k) {
    step = Math.max(1, Math.min(n, k));
    const st = all[step - 1];
    scenes.forEach((g, i) => g.classList.toggle("on", i === step - 1));
    dots.forEach((dot, i) => dot.classList.toggle("on", i === step - 1));
    lines.forEach((b, i) => { if (i === step - 1) b.setAttribute("aria-current", "step"); else b.removeAttribute("aria-current"); });
    title.textContent = st.title;
    cap.innerHTML = markup(st.caption);
    count.textContent = pad(step);
    svg.setAttribute("aria-label", `Figure for step ${step} of ${n}: ${st.title}`);
    prev.setAttribute("aria-disabled", String(step === 1));
    next.setAttribute("aria-disabled", String(step === n));
    arm();
  }
  function arm() {
    clearTimeout(timer);
    bar.classList.remove("run");
    if (!playing) return;
    void bar.getBoundingClientRect();
    bar.classList.add("run");
    timer = setTimeout(() => { if (step < n) show(step + 1); else setPlaying(false); }, PERIOD);
  }
  function setPlaying(on) {
    playing = on && !still.matches;
    panel.classList.toggle("playing", playing);
    play.textContent = playing ? "Pause" : "Play";
    arm();
  }
  function motion() {
    play.hidden = still.matches;
    if (still.matches) setPlaying(false);
  }
  function fromHash(scroll) {
    const m = /^#step-(\d)$/.exec(location.hash);
    if (!m || Number(m[1]) < 1 || Number(m[1]) > n) return false;
    show(Number(m[1]));
    if (scroll) panel.scrollIntoView({ block: "center" });
    return true;
  }

  prev.addEventListener("click", () => show(step - 1));
  next.addEventListener("click", () => show(step + 1));
  play.addEventListener("click", () => {
    if (!playing && step === n) show(1);
    setPlaying(!playing);
  });
  lines.forEach((b) => b.addEventListener("click", () => show(Number(b.dataset.step))));
  panel.addEventListener("keydown", (e) => {
    if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
    const to = { ArrowRight: step + 1, ArrowLeft: step - 1, Home: 1, End: n }[e.key];
    if (to === undefined) return;
    e.preventDefault();
    show(to);
  });
  still.addEventListener("change", motion);
  document.addEventListener("visibilitychange", () => { if (document.hidden) setPlaying(false); });
  window.addEventListener("hashchange", () => fromHash(true));

  motion();
  if (!fromHash(true)) show(1);
}

if (typeof document !== "undefined") {
  const panel = document.getElementById("walk"), list = document.getElementById("steps");
  if (panel && list) start(panel, list);
}
