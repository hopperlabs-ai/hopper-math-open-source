// Sizes in the complete-graph construction. d is a power of two, at least 8. L is the number of stages.
// Positions m = 2L + 6d - 3. One stage multiplies by h = (d/4)^(d-3).
export function construction(d, L) {
  const b = BigInt(d / 4), h = b ** BigInt(d - 3);
  const S = (b ** BigInt(d - 2) - 1n) / (b - 1n);          // x_0 + ... + x_{d-3}, with x_i = b^i
  const chain = (h ** BigInt(L) - 1n) / (h - 1n);          // 1 + h + ... + h^(L-1)
  const rows = (2n * BigInt(d) * S - 1n - h) * chain + 1n + h ** BigInt(L);
  return { d, L, m: 2 * L + 6 * d - 3, h, gap: h ** BigInt(L), rows, gapLog2: L * (d - 3) * Math.log2(d / 4) };
}
export function log2big(n) {
  const s = n.toString(2);
  return s.length - 1 + Math.log2(Number("0b1" + s.slice(1, 53)) / 2 ** Math.min(52, s.length - 1));
}
/** Largest exponent L(d-3)log2(d/4) reachable with at most m positions. */
export function best(m) {
  let top = 0;
  for (let d = 8; 6 * d - 1 <= m; d *= 2) top = Math.max(top, Math.floor((m - 6 * d + 3) / 2) * (d - 3) * Math.log2(d / 4));
  return top;
}
/** log2 of the upper bound N(r+1)r! with N = 2^m and r = 1 + m + m(m-1)/2. */
export function upper(m) {
  const r = 1 + m + (m * (m - 1)) / 2;
  const lf = (r * Math.log(r) - r + 0.5 * Math.log(2 * Math.PI * r)) / Math.LN2;
  return m + Math.log2(r + 1) + lf;
}
/** The exponent proved in Lean for m of at least 72. */
export const leanBound = (m) => Math.floor((m * (m - 54) * (Math.floor(Math.log2(m)) - 6)) / 54);

const el = (id) => document.getElementById(id);
if (typeof document !== "undefined" && el("demo")) start();

function start() {
  const W = 560, H = 360, box = { l: 86, r: 16, t: 14, b: 40 };
  const xs = [45, 1300], ys = [4, 2.2e7];
  const X = (m) => box.l + (W - box.l - box.r) * Math.log(m / xs[0]) / Math.log(xs[1] / xs[0]);
  const Y = (v) => H - box.b - (H - box.t - box.b) * Math.log(Math.max(v, ys[0]) / ys[0]) / Math.log(ys[1] / ys[0]);
  const series = [
    ["Upper bound", "#9fb4bf", upper, "4 3"],
    ["This construction", "#62dfcc", best, ""],
    ["2ᵐ, conjectured for K(m,m)", "#ffc270", (m) => m, ""],
    ["about m², 2010", "#c9a6f2", (m) => 2 * Math.log2(m), ""],
    ["2m − 2, 2003", "#7fb2e8", (m) => Math.log2(2 * m - 2), ""],
  ];
  const pow = (e) => `2<sup><span class="walk-sr">to the power </span>${e}</sup>`;
  let frame = "";
  for (const m of [50, 100, 200, 400, 800]) frame += `<line class="grid" x1="${X(m)}" x2="${X(m)}" y1="${box.t}" y2="${H - box.b}"/><text x="${X(m)}" y="${H - box.b + 17}" text-anchor="middle">${m}</text>`;
  for (const e of [1, 2, 3, 4, 5, 6, 7]) frame += `<line class="grid" x1="${box.l}" x2="${W - box.r}" y1="${Y(10 ** e)}" y2="${Y(10 ** e)}"/><text x="${box.l - 8}" y="${Y(10 ** e) + 4}" text-anchor="end">2<tspan dy="-5" font-size="9">${(10 ** e).toLocaleString("en-US")}</tspan></text>`;
  frame += `<text x="${(W + box.l) / 2}" y="${H - 6}" text-anchor="middle">positions m</text><text transform="translate(13 ${(H - box.b) / 2 + 20}) rotate(-90)" text-anchor="middle">rows in one move</text>`;
  for (const [, colour, f, dash] of series) {
    let dPath = "";
    for (let m = xs[0]; m <= xs[1]; m += m < 200 ? 1 : 4) { const v = f(m); if (v > 0) dPath += `${dPath ? "L" : "M"}${X(m).toFixed(1)} ${Y(v).toFixed(1)}`; }
    frame += `<path d="${dPath}" stroke="${colour}"${dash ? ` stroke-dasharray="${dash}"` : ""}/>`;
  }
  el("legend").innerHTML = series.map(([name]) => `<span><i></i>${name}</span>`).join("");
  [...el("legend").querySelectorAll("i")].forEach((dot, k) => { dot.style.background = series[k][1]; });

  const ds = el("d"), ls = el("l");
  function draw() {
    const d = 2 ** Number(ds.value), L = Number(ls.value), c = construction(d, L), lg = log2big(c.rows);
    el("dn").textContent = String(d);
    ds.setAttribute("aria-valuetext", String(d));
    el("ln").textContent = String(L);
    el("size").innerHTML = pow(lg >= 1000 ? Math.round(lg).toLocaleString("en-US") : lg.toFixed(1));
    const digits = c.rows.toString().length;
    const over = lg > c.m;
    el("verdict").innerHTML = over ? `More than ${pow(c.m)}, the size conjectured to suffice on K(${c.m},${c.m}).` : `Below ${pow(c.m)} at this size. Add stages.`;
    el("verdict").dataset.ok = String(over);
    const fact = (k, v) => `<div><dt>${k}</dt><dd>${v}</dd></div>`;
    el("facts").innerHTML =
      fact("Positions m", String(c.m)) +
      fact("One stage", `× ${c.h < 10n ** 12n ? c.h.toLocaleString("en-US") : pow((d - 3) * Math.log2(d / 4))}`) +
      fact("All-zero rows", `0 in one table, ${pow(c.gapLog2.toLocaleString("en-US"))} in the other`) +
      fact("Rows per table", digits <= 15 ? c.rows.toLocaleString("en-US") : `${digits.toLocaleString("en-US")} digits`);
    el("chart").innerHTML = frame + (c.m <= xs[1] && lg <= ys[1]
      ? `<circle cx="${X(c.m)}" cy="${Y(lg)}" r="6.5" fill="#0d2836" stroke="#fff" stroke-width="2.2"/><text x="${X(c.m) + (X(c.m) > 400 ? -11 : 11)}" y="${Y(lg) - 11}" text-anchor="${X(c.m) > 400 ? "end" : "start"}" fill="#fff" font-weight="600" paint-order="stroke" stroke="#0d2836" stroke-width="4">d = ${d}, L = ${L}</text>`
      : "");
    document.querySelectorAll("#demo button[data-d]").forEach((b) => b.setAttribute("aria-pressed", String(b.dataset.d === ds.value && b.dataset.l === ls.value)));
  }
  ds.addEventListener("input", draw);
  ls.addEventListener("input", draw);
  document.querySelectorAll("#demo button[data-d]").forEach((b) => b.addEventListener("click", () => { ds.value = b.dataset.d; ls.value = b.dataset.l; draw(); }));
  draw();
}
