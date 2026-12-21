import {inspect, size} from './model.mjs';

const el = id => document.getElementById(id);
const scene = el('orbit');
const layer = el('lights');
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

// One point sprite per survey. Compute the surface normal on a unit sphere
// in the fragment shader. The same scene has a Canvas 2D fallback.
function sphereProgram(gl) {
  function shader(type, text) {
    const s = gl.createShader(type);
    gl.shaderSource(s, text);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(s));
    return s;
  }
  const program = gl.createProgram();
  gl.attachShader(program, shader(gl.VERTEX_SHADER, `#version 300 es
    layout(location=0) in vec3 center;
    layout(location=1) in vec3 tint;
    out vec3 color;
    void main(){
      gl_Position=vec4(center.xy,0.,1.);
      gl_PointSize=center.z;
      color=tint;
    }`));
  gl.attachShader(program, shader(gl.FRAGMENT_SHADER, `#version 300 es
    precision highp float;
    in vec3 color;
    out vec4 pixel;
    void main(){
      vec2 xy=2.*gl_PointCoord-1.;
      float d=dot(xy,xy);
      float edge=max(.01, fwidth(d));
      vec3 normal=vec3(xy,sqrt(max(0.,1.-d)));
      vec3 light=normalize(vec3(-.4,-.6,.8));
      float diffuse=max(0.,dot(light,normal));
      float shine=pow(max(0.,dot(normal,normalize(light+vec3(0.,0.,1.)))),18.);
      float alpha=1.-smoothstep(1.-edge,1.,d);
      vec3 base=color*(.29+.75*diffuse)+.55*shine+.3*pow(1.-normal.z,3.);
      pixel=vec4(base*alpha,alpha);
    }`));
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
  gl.useProgram(program);
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  for (let i = 0; i < 2; i++) {
    gl.enableVertexAttribArray(i);
    gl.vertexAttribPointer(i, 3, gl.FLOAT, false, 24, i * 12);
  }
  gl.enable(gl.BLEND);
  gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  return beads => {
    const data = beads.flatMap(p => [p.x / 360 - 1, 1 - p.y / 270, p.r * layer.width / 360,
      ...p.tint.map(v => v / 255)]);
    gl.viewport(0, 0, layer.width, layer.height);
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(data), gl.DYNAMIC_DRAW);
    gl.drawArrays(gl.POINTS, 0, beads.length);
  };
}

let drawGPU;
function initGPU() {
  const gl = layer.getContext('webgl2', {alpha: true});
  if (gl) {
    try { drawGPU = sphereProgram(gl); }
    catch { drawGPU = null; }
  }
  layer.hidden = !drawGPU;
}
initGPU();
layer.addEventListener('webglcontextlost', e => {
  e.preventDefault();
  drawGPU = null;
  layer.hidden = true;
  draw();
});
layer.addEventListener('webglcontextrestored', () => { initGPU(); draw(); });

function line(points, color, width) {
  ctx.beginPath();
  for (const p of points) ctx.lineTo(p.x, p.y);
  ctx.strokeStyle = color;
  ctx.lineWidth = width;
  ctx.stroke();
}

function draw() {
  const width = Math.max(360, Math.round(scene.clientWidth * Math.min(devicePixelRatio || 1, 2)));
  for (const canvas of [scene, layer]) {
    if (canvas.width !== width) {
      canvas.width = width;
      canvas.height = Math.round(width * .75);
    }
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
    const tint = state.both[i] ? [255,193,87] : t ? [128,239,244] : [145,161,216];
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
  if (drawGPU) return drawGPU(beads);
  for (const {x,y,r,tint} of beads) {
    const shine = ctx.createRadialGradient(x-r*.36,y-r*.4,0,x,y,r);
    shine.addColorStop(0,'white');
    shine.addColorStop(.34,'rgb('+tint.join(',')+')');
    shine.addColorStop(1,'#274267');
    ctx.beginPath();
    ctx.arc(x, y, r, 0, TAU);
    ctx.fillStyle = shine;
    ctx.fill();
  }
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
  draw();
}

let drag;
function rotate(x,y) {
  yaw += x;
  pitch = Math.min(.72, Math.max(.13, pitch + y));
  draw();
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
function reset() { yaw = .12; pitch = .47; draw(); }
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
new ResizeObserver(draw).observe(scene);
