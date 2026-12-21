// Shared behaviour for the Original research pages: refreshes each files table from results.json.
const size = (n) => n < 1024 ? `${n} B` : n < 1048576 ? `${Math.round(n / 1024)} KB` : `${(n / 1048576).toFixed(1)} MB`;
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);

export function fileRows(result) {
  return result.files.map((f) =>
    `<tr><td><a href="./${esc(f.name)}"${f.download ? " download" : ""}>${esc(f.label)}</a><small>${esc(f.name)} · ${size(f.bytes)}</small></td>` +
    `<td>${esc(f.about)}</td><td title="${esc(f.sha256)}">${esc(f.sha256.slice(0, 16))}…</td></tr>`).join("");
}

async function fill() {
  const tables = [...document.querySelectorAll("table[data-files]")];
  if (!tables.length) return;
  const base = new URL("./results.json", import.meta.url);
  const record = await (await fetch(base)).json();
  for (const table of tables) {
    const result = record.results.find((r) => r.id === table.dataset.files);
    if (result) table.tBodies[0].innerHTML = fileRows(result);
  }
}

// Each page already carries its rows, so a failed load changes nothing unless a table is empty.
if (typeof document !== "undefined") fill().catch(() => {
  for (const table of document.querySelectorAll("table[data-files]"))
    if (!table.tBodies[0].rows.length) table.tBodies[0].innerHTML = '<tr><td colspan="3">The file list did not load. <a href="./SHA256SUMS">Open the checksum list</a>.</td></tr>';
});
