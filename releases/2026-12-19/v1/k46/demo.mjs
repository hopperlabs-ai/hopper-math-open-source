// The two tables on K(4,6). Words are X Y Z T H1..H6. Table 1 uses `a`, table 2 uses `b`.
export const groups = [
  { a: "0000000000", b: "0001000000", copies: 1 },
  { a: "1001010001", b: "1000010001", copies: 4 },
  { a: "0101110010", b: "0100110010", copies: 1 },
  { a: "1100111001", b: "1101111001", copies: 3 },
  { a: "0010000011", b: "0011000011", copies: 6 },
  { a: "1011001011", b: "1010001011", copies: 5 },
  { a: "0111100111", b: "0110100111", copies: 2 },
  { a: "1110011111", b: "1111011111", copies: 2 },
];
export const left = ["X", "Y", "Z", "T"];

// Rows in switching order: one entry per row, naming its group.
export const order = groups.flatMap((g, i) => Array.from({ length: g.copies }, () => i));

/** Pair counts of the table in which the first n rows have been switched to B. Index: 24·left + 4·right + 2·leftBit + rightBit. */
export function counts(n) {
  const out = new Array(96).fill(0);
  order.forEach((g, k) => {
    const w = k < n ? groups[g].b : groups[g].a;
    for (let i = 0; i < 4; i++) for (let j = 0; j < 6; j++) out[24 * i + 4 * j + 2 * Number(w[i]) + Number(w[4 + j])]++;
  });
  return out;
}

const target = counts(0);
const el = (id) => document.getElementById(id);

if (typeof document !== "undefined" && el("demo")) start();

function start() {
  const cube = el("cube"), slider = el("n"), pairs = el("pairs");
  let yaw = 0.57, pitch = 0.37, drag = null;

  el("groups").innerHTML = groups.map((g) =>
    `<tr><td>${g.a.slice(0, 3)}</td><td>${g.a.slice(4)}</td><td>${g.copies}</td><td>${g.a[3]}</td><td>${g.b[3]}</td></tr>`).join("");

  pairs.style.gridTemplateColumns = "18px repeat(6,minmax(0,1fr))";
  pairs.innerHTML = "<span></span>" + [1, 2, 3, 4, 5, 6].map((j) => `<b>H${j}</b>`).join("") +
    left.map((name, i) => `<b>${name}</b>` + [0, 1, 2, 3, 4, 5].map((j) => `<span class="cell" data-pair="${i * 6 + j}"><i></i><i></i><i></i><i></i></span>`).join("")).join("");
  const marks = [...pairs.querySelectorAll(".cell i")];

  function draw() {
    const n = Number(slider.value), now = counts(n);
    let ok = 0;
    now.forEach((v, k) => { const same = v === target[k]; ok += same; marks[k].classList.toggle("off", !same); });
    el("num").textContent = `${n} of 24`;
    el("match").textContent = `${ok} / 96`;
    const verdict = el("verdict");
    verdict.dataset.ok = String(ok === 96);
    verdict.textContent = n === 0 ? "Table 1." : n === 24 ? "Table 2. Every row changed and every count is back."
      : `Not a table with this report: ${96 - ok} counts are off.`;
    document.querySelectorAll("#demo button[data-n]").forEach((b) => b.setAttribute("aria-pressed", String(Number(b.dataset.n) === n)));

    const tags = groups.map(() => []);
    order.forEach((g, k) => tags[g].push((k < n ? groups[g].b : groups[g].a)[3] === "1"));
    const nodes = groups.map((g, i) => {
      const x = g.a[0] === "1" ? 1 : -1, y = g.a[1] === "1" ? -1 : 1, z = g.a[2] === "1" ? 1 : -1;
      const rx = Math.cos(yaw) * x - Math.sin(yaw) * z, rz = Math.sin(yaw) * x + Math.cos(yaw) * z;
      return { i, sx: 92 * rx, sy: 86 * (y * Math.cos(pitch) + rz * Math.sin(pitch)), depth: rz * Math.cos(pitch) - y * Math.sin(pitch), key: g.a.slice(0, 3) };
    });
    let svg = "";
    for (const p of nodes) for (const q of nodes) {
      if (p.i < q.i && [0, 1, 2].filter((c) => p.key[c] !== q.key[c]).length === 1)
        svg += `<line x1="${p.sx}" y1="${p.sy}" x2="${q.sx}" y2="${q.sy}" stroke="#55778a" stroke-width="1.4"/>`;
    }
    for (const p of [...nodes].sort((s, t) => s.depth - t.depth)) {
      svg += `<g transform="translate(${p.sx} ${p.sy})"><rect x="-25" y="-24" width="50" height="48" rx="10" fill="#14313f" stroke="#5f8194"/>` +
        `<text text-anchor="middle" y="-8" fill="#cfe1ea" font-family="ui-monospace,monospace" font-size="15">${p.key}</text>`;
      tags[p.i].forEach((on, j) => { const cx = (j % 3 - 1) * 12, cy = 4 + 11 * Math.floor(j / 3);
        svg += on ? `<circle cx="${cx}" cy="${cy}" r="4.3" fill="#ffc270"/>` : `<circle cx="${cx}" cy="${cy}" r="3.4" fill="none" stroke="#62dfcc" stroke-width="1.8"/>`; });
      svg += "</g>";
    }
    cube.innerHTML = svg;
  }

  slider.addEventListener("input", draw);
  document.querySelectorAll("#demo button[data-n]").forEach((b) => b.addEventListener("click", () => { slider.value = b.dataset.n; draw(); }));
  cube.style.touchAction = "none";
  cube.style.cursor = "grab";
  cube.addEventListener("pointerdown", (e) => { drag = [e.clientX, e.clientY, yaw, pitch]; cube.setPointerCapture(e.pointerId); });
  cube.addEventListener("pointermove", (e) => { if (drag) { yaw = drag[2] + (e.clientX - drag[0]) / 95; pitch = Math.max(-1.1, Math.min(1.1, drag[3] + (e.clientY - drag[1]) / 95)); draw(); } });
  cube.addEventListener("lostpointercapture", () => { drag = null; });
  cube.addEventListener("keydown", (e) => {
    if (!e.key.startsWith("Arrow")) return;
    e.preventDefault();
    yaw += 0.1 * ((e.key === "ArrowRight") - (e.key === "ArrowLeft"));
    pitch = Math.max(-1.1, Math.min(1.1, pitch + 0.1 * ((e.key === "ArrowDown") - (e.key === "ArrowUp"))));
    draw();
  });
  draw();
}
