import {inspect, size} from './model.mjs';

const el = id => document.getElementById(id);
const scene = el('orbit');
const ctx = scene.getContext('2d');
const TAU = Math.PI * 2;
const params = new URLSearchParams(location.search);
const valid = (key, min, max, fallback) => {
  const value = Number(params.get(key));
  return params.has(key) && Number.isInteger(value) && value >= min && value <= max ? value : fallback;
};
el('n').value = valid('n', 0, size, 8);
el('h').value = valid('h', 1, 6, 1);

// The two rings are 3D circles at fixed heights. Project each sample through
// the same perspective camera so the beads stay attached during rotation.
let yaw = 0.12, pitch = 0.47, state, h;
function project(angle, height, radius = 1) {
  const x = Math.cos(angle + yaw) * radius;
  const z = Math.sin(angle + yaw) * radius;
  const depth = z * Math.cos(pitch) + height * Math.sin(pitch);
  const y = z * Math.sin(pitch) - height * Math.cos(pitch);
  const s = 1 / (1 - depth / 6);
  return {x: 360 + 242 * x * s, y: 252 + 220 * y * s, s, depth};
}

// A small reusable Canvas sheet makes the first frame independent of WebGL.
const cell = 64;
const palette = [[145,161,216], [128,239,244], [255,193,87]];
const fallback = document.createElement('canvas');
fallback.width = palette.length * cell;
fallback.height = cell;
const brush = fallback.getContext('2d');
palette.forEach((rgb, i) => {
  const r = cell/2, x = i*cell + r;
  const shine = brush.createRadialGradient(x-r*.36,r*.6,0,x,r,r);
  shine.addColorStop(0,'white');
  shine.addColorStop(.34,'rgb('+rgb.join(',')+')');
  shine.addColorStop(1,'#274267');
  brush.beginPath();
  brush.arc(x, r, r, 0, TAU);
  brush.fillStyle = shine;
  brush.fill();
});

let sheet = fallback;
function lightBeads() {
  if (typeof OffscreenCanvas !== 'function' || typeof Worker !== 'function') return;
  let worker;
  try {
    worker = new Worker(new URL('./beads.mjs', import.meta.url), {type:'module'});
    worker.onmessage = ({data}) => {
      worker.terminate();
      if (data) {
        sheet = data;
        redraw();
      }
    };
    worker.onerror = e => { e.preventDefault(); worker.terminate(); };
    worker.onmessageerror = () => worker.terminate();
    worker.postMessage({cell, palette});
  } catch {
    worker?.terminate();
  }
}

let pending = false;
function redraw() {
  if (pending) return;
  pending = true;
  requestAnimationFrame(draw);
}

function line(points, color, width) {
  ctx.beginPath();
  for (const p of points) ctx.lineTo(p.x, p.y);
  ctx.strokeStyle = color;
  ctx.lineWidth = width;
  ctx.stroke();
}

function draw() {
  pending = false;
  const width = Math.max(360, Math.round(scene.clientWidth * Math.min(devicePixelRatio || 1, 2)));
  if (scene.width !== width) {
    scene.width = width;
    scene.height = Math.round(width * .75);
  }
  ctx.setTransform(width / 720, 0, 0, scene.height / 540, 0, 0);
  ctx.clearRect(0, 0, 720, 540);
  const orbit = (height, radius) => Array.from({length: 145}, (_, i) => project(i * TAU / 144, height, radius));
  for (const y of [.48, -.48]) {
    line(orbit(y, 1), '#6695b0', 1.3);
    line(orbit(y, .94), '#42759780', 1);
    line(orbit(y, 1.06), '#42759780', 1);
  }
  const beads = state.table.map((word, i) => {
    const a = i * TAU / size;
    const t = Number(word[3]);
    const marked = word[h + 3] === '1';
    const track = [project(a, -.48), project(a, .48)];
    const p = track[t];
    const hollow = track[1-t];
    const tint = state.both[i] ? 2 : t;
    return {...p, track, hollow, marked, tint, r: (marked ? 13 : 10) * p.s};
  }).sort((a,b) => a.depth - b.depth);
  for (const p of beads) {
    line(p.track, p.marked ? '#caeefad0' : '#5274968a', p.marked ? 2 : 1.3);
    ctx.beginPath();
    ctx.arc(p.hollow.x, p.hollow.y, p.hollow.s * 4, 0, TAU);
    ctx.fillStyle = '#132a40';
    ctx.fill();
    ctx.strokeStyle = '#8badc5';
    ctx.stroke();
    if (p.marked) {
      ctx.beginPath();
      ctx.arc(p.x, p.y, p.r + 4, 0, TAU);
      ctx.strokeStyle = '#eeffff';
      ctx.stroke();
    }
  }
  // Rings, outlines and depth-sorted beads share this frame's projection.
  for (const {x,y,r,tint} of beads) {
    ctx.drawImage(sheet, tint * cell, 0, cell, cell, x-r, y-r, 2*r, 2*r);
  }
  scene.dataset.renderer = sheet === fallback ? 'canvas' : 'atlas';
}

function update() {
  h = Number(el('h').value);
  const n = Number(el('n').value);
  state = inspect(n,h);
  el('match').textContent = state.matched;
  el('amount').textContent = n + ' / ' + size;
  el('verdict').textContent = n === 0 ? 'Table A supplies the original counts.' :
    n === size ? 'Every row has changed. Every count matches.' :
    (96-state.matched) + ' counts differ. This step changes the report.';
  el('selection').textContent = 'Gold beads mark rows with T and H' + h + ' both equal to 1. There are ' + state.pair[3] + ' now and ' + state.target[3] + ' in A.';
  el('share').href = '?n=' + n + '&h=' + h;
  document.querySelectorAll('[data-n]').forEach(b => b.setAttribute('aria-pressed', String(+b.dataset.n === n)));
  document.querySelectorAll('#old td').forEach((cell,i) => { cell.textContent = state.target[i]; });
  document.querySelectorAll('#now td').forEach((cell,i) => {
    cell.textContent = state.pair[i];
    cell.toggleAttribute('data-changed', state.pair[i] !== state.target[i]);
  });
  redraw();
}

let drag;
function rotate(x,y) {
  yaw += x;
  pitch = Math.min(.72, Math.max(.13, pitch + y));
  redraw();
}
scene.addEventListener('pointerdown', e => {
  scene.setPointerCapture(e.pointerId);
  drag = e;
});
scene.addEventListener('pointermove', e => {
  if (drag?.pointerId !== e.pointerId) return;
  rotate((drag.clientX - e.clientX) * .012, (e.clientY - drag.clientY) * .005);
  drag = e;
});
scene.addEventListener('lostpointercapture', () => { drag = null; });
function reset() { yaw = .12; pitch = .47; redraw(); }
scene.addEventListener('keydown', e => {
  if (e.key === 'Home') reset();
  else if (e.key.startsWith('Arrow')) rotate(.12 * ((e.key === 'ArrowLeft') - (e.key === 'ArrowRight')),
    .05 * ((e.key === 'ArrowDown') - (e.key === 'ArrowUp')));
  else return;
  e.preventDefault();
});
el('reset').addEventListener('click', reset);
el('n').addEventListener('input', update);
el('h').addEventListener('change', update);
document.querySelectorAll('[data-n]').forEach(b => b.addEventListener('click', () => {
  el('n').value = b.dataset.n;
  update();
}));
document.querySelector('.board').hidden = false;
update();
new ResizeObserver(redraw).observe(scene);
scene.addEventListener('contextrestored', redraw);
lightBeads();
