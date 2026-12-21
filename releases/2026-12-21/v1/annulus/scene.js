// Higher Neumann modes on a circular annulus. Copyright 2026 HopperLabs.
// SPDX-License-Identifier: MIT
(() => {
  'use strict';

  const byId = id => document.getElementById(id);
  const pi = Math.PI;
  const clamp = (x, a, b) => Math.max(a, Math.min(x, b));
  const natural = new Intl.NumberFormat('en', { maximumFractionDigits: 3 });
  const two = value => value.toFixed(2);
  const radius = byId('radius');
  const angular = byId('angular');
  const radial = byId('radial');
  const preset = [...document.querySelectorAll('[data-r]')];
  const motion = byId('motion');
  const tour = document.querySelector('[data-tour]');
  const progress = byId('progress');
  let canvas = byId('wave');
  const chart = byId('chart');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const ink = { muted: '#afc4d3', teal:'#64ebd5', amber:'#ffbf72', axis:'#294059', light:'#f1f7fa' };

  // Finite volumes at cell centres. The flux at each radial boundary is zero.
  // Conjugating by sqrt(mass) makes the radial eigenproblem symmetric.
  function matrix(a, m, n) {
    const diag = new Float64Array(n);
    const off = new Float64Array(n);
    const r = new Float64Array(n);
    const h = (1 - a) / n;
    for (let i = 0; i < n; i++) {
      const s = r[i] = a + (i + 0.5) * h;
      const inner = i === 0 ? 0 : a + i * h;
      const outer = i === n - 1 ? 0 : a + (i + 1) * h;
      diag[i] = (inner + outer) / (s * h * h) + (m * m) / (s * s);
      if (i) off[i] = -inner / (Math.sqrt(s * r[i-1]) * h * h);
    }
    return { diag, off, r, h, n };
  }

  // Sign changes in an LDL^T factorization count modes below a trial energy.
  function below(A, energy) {
    let pivot = 1, count = 0;
    for (let i = 0; i < A.n; i++) {
      pivot = A.diag[i] - energy - A.off[i] ** 2 / pivot;
      if (Math.abs(pivot) < 1e-16) pivot = -1e-16;
      if (pivot < 0) count++;
    }
    return count;
  }

  function eigen(A, j) {
    let low = 0, high = 16;
    while (below(A, high) <= j) high *= 2;
    for (let i = 0; i < 44; i++) {
      const middle = 0.5 * (low + high);
      if (below(A, middle) <= j) low = middle;
      else high = middle;
    }
    return 0.5 * (low + high);
  }

  // Inverse iteration on the fine grid. Fix the arbitrary sign at the inner rim.
  function eigenvector(A, j, energy) {
    const {n, diag, off, r} = A;
    const pivots = new Float64Array(n);
    const x = Float64Array.from(r, (s, i) => Math.sqrt(s) * Math.cos(pi * j * (i + .5) / n));
    const shift = energy - 1e-6 * Math.max(energy, 1);
    for (let step = 0; step < 3; step++) {
      pivots[0] = diag[0] - shift;
      for (let i = 1; i < n; i++) {
        const d = off[i] / pivots[i-1];
        pivots[i] = diag[i] - shift - d * off[i];
        if (Math.abs(pivots[i]) < 1e-16) pivots[i] = -1e-16;
        x[i] -= d * x[i-1];
      }
      x[n-1] /= pivots[n-1];
      for (let i = n - 2; i >= 0; i--) x[i] = (x[i] - off[i+1] * x[i+1]) / pivots[i];
      const norm = Math.hypot(...x);
      for (let i = 0; i < n; i++) x[i] /= norm;
    }
    let peak = 0;
    for (let i = 0; i < n; i++) {
      x[i] /= Math.sqrt(r[i]);
      peak = Math.max(peak, Math.abs(x[i]));
    }
    const scale = Math.sign(x[0] || 1) / peak;
    return x.map(v => v * scale);
  }

  function solve(a) {
    const orders = [];
    const levels = [];
    // m² is a lower bound. Orders 7 and higher are above the chart.
    for (let m = 0; m <= 6; m++) {
      const fine = matrix(a, m, 224);
      const coarse = matrix(a, m, 112);
      const count = Math.max(2, below(fine, 42));
      const values = [];
      for (let j = 0; j < count; j++) {
        const neutral = !m && !j;
        const row = neutral ? 0 : eigen(fine, j);
        const estimate = neutral ? 0 : (4 * row - eigen(coarse, j)) / 3;
        const level = {m, j, row, estimate, mult:m ? 2 : 1};
        values.push(level);
        if (estimate <= 40) levels.push(level);
      }
      orders.push({fine, values});
    }
    levels.sort((a, b) => a.estimate - b.estimate);
    const second = orders[2].values[0].estimate;
    const count = levels.filter(level => level.estimate < 39.5).reduce((n, mode) => n + mode.mult, 0);
    return {a, orders, levels, second, count, area:(1 - a * a) / 4};
  }

  // A closed annular mesh. Vertices carry an eigenfunction amplitude and
  // its Cartesian derivatives. Only the scalar phase changes on each frame.
  function mesh(a, m, radialProfile, M, N) {
    const vertices = new Float32Array((M+1) * (N+1) * 8);
    const indices = new Uint16Array(M * N * 6);
    let v = 0, p = 0;
    const sample = t => {
      const u = clamp(t * radialProfile.length - 0.5, 0, radialProfile.length - 1);
      const lo = Math.floor(u), hi = Math.ceil(u);
      return radialProfile[lo] + (u - lo) * (radialProfile[hi] - radialProfile[lo]);
    };
    for (let i = 0; i <= M; i++) {
      const t = i / M, s = a + (1-a) * t;
      const f = sample(t);
      const df = (i && i < M) ? (sample(t+1/M) - sample(t-1/M)) * M / (2*(1-a)) : 0;
      for (let k = 0; k <= N; k++) {
        const angle = (k / N) * 2 * pi;
        const c = Math.cos(angle), d = Math.sin(angle);
        const cm = Math.cos(m * angle), sm = Math.sin(m * angle);
        const dr = df * cm, dt = -m * f * sm / s;
        vertices[v++] = s * c;
        vertices[v++] = s * d;
        vertices[v++] = f * cm;
        vertices[v++] = dr*c - dt*d;
        vertices[v++] = dr*d + dt*c;
        vertices[v++] = t;
        vertices[v++] = k/N;
        vertices[v++] = s;
        if (i && k) {
          const n = i*(N+1)+k;
          indices[p++] = n-N-2;
          indices[p++] = n-1;
          indices[p++] = n;
          indices[p++] = n-N-2;
          indices[p++] = n;
          indices[p++] = n-N-1;
        }
      }
    }
    return {vertices, indices, M, N};
  }

  const vertex = `
    attribute vec3 aPosition;
    attribute vec2 aGradient;
    attribute vec3 aPolar;
    uniform vec4 rotation;
    uniform vec3 view;
    varying vec3 polar;
    varying vec3 normal;
    varying float height;
    varying float depth;
    vec3 rotate(vec3 p) {
      float x = rotation.x * p.x - rotation.y * p.y;
      float y = rotation.y * p.x + rotation.x * p.y;
      return vec3(x, rotation.z*y + rotation.w*p.z, rotation.z*p.z - rotation.w*y);
    }
    void main() {
      height = aPosition.z * view.z;
      vec3 q = rotate(vec3(aPosition.xy, height * .245));
      normal = rotate(vec3(-aGradient * view.z * .245, 1.));
      polar = aPolar;
      depth = q.z;
      gl_Position = vec4(q.xy * view.xy, -q.z*.25, 1.-.095*q.z);
    }
  `;
  const fragment = `
    precision highp float;
    varying vec3 polar;
    varying vec3 normal;
    varying float height;
    varying float depth;
    uniform float width;
    float lattice(float v, float detail) {
      float d = abs(fract(v + .5) - .5);
      return 1. - smoothstep(.0,detail,d);
    }
    void main() {
      vec3 n = normalize(normal);
      if (!gl_FrontFacing) n = -n;
      vec3 sun = normalize(vec3(-.5,.78,.83));
      vec3 halfSun = normalize(sun + vec3(0.,0.,1.));
      float shade = .52 + .48 * max(dot(n, sun),0.);
      float spec = pow(max(dot(n, halfSun),0.),32.);
      float rim = pow(1. - abs(n.z),3.);
      vec3 base = vec3(.095,.29,.40);
      vec3 crest = vec3(.24,.98,.85);
      vec3 trough = vec3(1.,.57,.22);
      float density = smoothstep(.0,1.,pow(abs(height),.65));
      vec3 field = mix(base, height > .0 ? crest : trough, density);
      vec3 rgb = field * shade + .32 * spec + rim * vec3(.22,.32,.34);
      float rings = lattice(polar.x * 12.,.052) * smoothstep(.08,.3,width);
      float rays = lattice(polar.y * 72.,.041) * smoothstep(.05,.3,polar.z);
      float contour = lattice(height * 7.,.055) * smoothstep(.01,.15,abs(height));
      float edge = 1.-smoothstep(.0,min(.16,.009/width),min(polar.x,1.-polar.x));
      rgb += vec3(.35,.54,.58) * (rings*.42 + rays*.30 + contour*.44);
      rgb = mix(rgb,vec3(.79,.99,1.),edge*.82);
      rgb *= 1. + .105 * depth;
      gl_FragColor = vec4(rgb,1.);
    }
  `;

  function webGL(gl) {
    const shader = (type, text) => {
      const unit = gl.createShader(type);
      gl.shaderSource(unit, text);
      gl.compileShader(unit);
      if (!gl.getShaderParameter(unit, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(unit));
      return unit;
    };
    const program = gl.createProgram();
    gl.attachShader(program, shader(gl.VERTEX_SHADER, vertex));
    gl.attachShader(program, shader(gl.FRAGMENT_SHADER, fragment));
    gl.linkProgram(program);
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
    gl.useProgram(program);
    const loc = name => gl.getUniformLocation(program, name);
    const rotation = loc('rotation'), view = loc('view'), width = loc('width');
    const vb = gl.createBuffer(), ib = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, vb);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ib);
    for (const [name, offset, size] of [['aPosition',0,3],['aGradient',3,2],['aPolar',5,3]]) {
      const attr = gl.getAttribLocation(program, name);
      gl.enableVertexAttribArray(attr);
      gl.vertexAttribPointer(attr, size, gl.FLOAT, false, 32, 4 * offset);
    }
    gl.enable(gl.DEPTH_TEST);
    gl.clearColor(0,0,0,0);
    let length = 0;
    return {
      update(a, m, profile) {
        const {vertices,indices} = mesh(a, m, profile, 80, 288);
        length = indices.length;
        gl.bufferData(gl.ARRAY_BUFFER, vertices, gl.STATIC_DRAW);
        gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, indices, gl.STATIC_DRAW);
        gl.uniform1f(width, 1-a);
      },
      draw(yaw, tilt, scale, wave) {
        gl.viewport(0,0,canvas.width,canvas.height);
        gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
        gl.uniform4f(rotation, Math.cos(yaw), Math.sin(yaw), Math.sin(tilt), Math.cos(tilt));
        gl.uniform3f(view, 2*scale/canvas.width, 2*scale/canvas.height, wave);
        gl.drawElements(gl.TRIANGLES, length, gl.UNSIGNED_SHORT, 0);
      }
    };
  }

  // A depth-sorted software renderer for devices without WebGL.
  function projected(ctx) {
    let model = null, faces = null;
    return {
      update(a, m, profile) {
        model = mesh(a, m, profile, 24, 100);
        const {N, M} = model;
        faces = [];
        for (let i = 0; i < M; i++) for (let j = 0; j < N; j++) {
          const n = i * (N + 1) + j;
          faces.push([n,n+1,n+N+2,n+N+1,0,0]);
        }
      },
      draw(yaw, tilt, scale, wave) {
        const {vertices} = model;
        const c = Math.cos(yaw), s = Math.sin(yaw), d = Math.sin(tilt), b = Math.cos(tilt);
        const data = new Float32Array(vertices.length / 2);
        for (let i = 0; i < vertices.length; i += 8) {
          const p = i/2, x = c*vertices[i]-s*vertices[i+1], y = s*vertices[i]+c*vertices[i+1];
          const z = .245 * wave * vertices[i+2], depth = d*z-b*y;
          const k = scale / (1 - .095*depth);
          data[p] = canvas.width/2 + k*x;
          data[p+1] = canvas.height/2 - k*(d*y+b*z);
          data[p+2] = depth;
          data[p+3] = wave * vertices[i+2];
        }
        for (const face of faces) {
          const a = face[0]*4, b = face[2]*4;
          face[4] = .5 * (data[a+2]+data[b+2]);
          face[5] = .5 * (data[a+3]+data[b+3]);
        }
        faces.sort((a,b) => a[4]-b[4]);
        ctx.clearRect(0,0,canvas.width,canvas.height);
        ctx.lineWidth = .8;
        for (const face of faces) {
          const level = Math.pow(Math.abs(face[5]), .8);
          const toward = face[5] >= 0 ? [77,242,209] : [250,155,68];
          const base = [30,77,106];
          const color = base.map((x,i) => Math.round((x+(toward[i]-x)*level)*(1+.09*face[4])));
          ctx.fillStyle = 'rgb(' + color.join(',') + ')';
          ctx.strokeStyle = 'rgba(161,225,238,.36)';
          ctx.beginPath();
          for (let j = 0; j < 4; j++) {
            const p = 4 * face[j];
            ctx.lineTo(data[p],data[p+1]);
          }
          ctx.closePath();
          ctx.fill();
          ctx.stroke();
        }
      }
    };
  }

  function renderer() {
    const gl = canvas.getContext('webgl', {alpha:true, antialias:true, powerPreference:'low-power'});
    if (gl) {
      try {
        return webGL(gl);
      } catch (err) {
        // A canvas with an existing GL context cannot acquire a 2D context.
        const replacement = canvas.cloneNode(false);
        canvas.replaceWith(replacement);
        canvas = replacement;
      }
    }
    return projected(canvas.getContext('2d'));
  }

  function fit(target) {
    const scale = Math.min(window.devicePixelRatio || 1, 2);
    const w = Math.max(1, Math.round(target.clientWidth * scale));
    const h = Math.max(1, Math.round(target.clientHeight * scale));
    if (w !== target.width || h !== target.height) {
      target.width = w;
      target.height = h;
    }
    return scale;
  }

  function countChart(state) {
    const ctx = chart.getContext('2d');
    const scale = fit(chart);
    ctx.setTransform(scale,0,0,scale,0,0);
    const w = chart.width / scale, h = chart.height / scale;
    const maxCount = state.levels.reduce((n, x) => n + x.mult, 0);
    const cap = Math.ceil((maxCount + 1) / 4) * 4;
    const x = e => 29 + (w - 48) * e / 40;
    const y = n => h - 35 - (h - 49) * n / cap;
    function segment(x0,y0,x1,y1,color,lw=1) {
      ctx.beginPath();
      ctx.moveTo(x0,y0);
      ctx.lineTo(x1,y1);
      ctx.strokeStyle = color;
      ctx.lineWidth = lw;
      ctx.stroke();
    }
    function point(a,b,r,fill,stroke) {
      ctx.beginPath();
      ctx.arc(a,b,r,0,2*pi);
      ctx.fillStyle = fill;
      ctx.fill();
      ctx.strokeStyle = stroke;
      ctx.lineWidth = 1.4;
      ctx.stroke();
    }
    ctx.clearRect(0,0,w,h);
    ctx.font = '11px ui-monospace, monospace';
    ctx.textAlign = 'right';
    ctx.fillStyle = ink.muted;
    for (let c = 0; c <= cap; c += 4) {
      segment(x(0),y(c),x(40),y(c),ink.axis);
      ctx.fillText(c, x(0) - 8, y(c) + 4);
    }
    ctx.textAlign = 'center';
    for (let e = 0; e <= 40; e+=10) ctx.fillText(e,x(e),h-18);
    ctx.fillText('Energy E',x(20),h-2);
    segment(x(0),y(0),x(40),y(40*state.area),ink.amber,1.8);
    let k = 0, prev = 0;
    for (const level of state.levels) {
      const energy = level.estimate;
      segment(x(prev),y(k),x(energy),y(k),ink.teal,1.9);
      segment(x(energy),y(k),x(energy),y(k+level.mult),'#488985',1);
      point(x(energy),y(k),2.3,ink.teal,ink.teal);
      k += level.mult;
      point(x(energy),y(k),2.4,'#081323',ink.teal);
      prev = energy;
    }
    segment(x(prev),y(k),x(40),y(k),ink.teal,1.9);
    for (const [energy,count,label] of [[state.second,3,'ν₃'],[39.5,state.count,'39.5']]) {
      const xx = x(energy), top = y(count), bottom = y(state.area*energy);
      segment(xx,top,xx,bottom,ink.light,2);
      point(xx,top,3.4,ink.light,ink.light);
      point(xx,bottom,3,ink.amber,ink.amber);
      ctx.fillStyle = ink.light;
      ctx.textAlign = energy > 35 ? 'right' : 'center';
      ctx.fillText(label,xx- (energy>35 ? 4 : 0),top-10);
    }
  }

  let driver = renderer();
  let frame = 0, last = 0, inView = true, dirty = true;
  let spectrum, mode, profile;
  let yaw = -.56, tilt = .58, osc = 0;
  let running = !reduced.matches;
  let guided = false, seconds = 0, index = -1;
  const steps = [
    [0,8,1,0,'Start at the first tone','Two orientations share this energy. The zero mode came first. We now look strictly above this pair.'],
    [7,8,2,0,'Look for the next jump','The second positive tone is ν₃. Three modes lie strictly below it. For this small hole, no other eligible energy has a smaller surplus.'],
    [15,50,2,0,'Widen the hole','At half radius the second tone has a lead of about 1.65 modes over the area prediction. Can another energy get closer?'],
    [22,50,4,0,'Count up to 39.5','Here is the fourth angular pair. At energy 39.5 only nine modes count, and the surplus drops to 1.594. The second tone loses.'],
    [30,50,0,1,'The next radial wave','This shape changes sign on a circle. The proof keeps every radially excited mode at or above 39.5 for the half-radius hole.'],
    [37,97,2,0,'A narrow ring','The second tone wins again. Small and large holes give the same answer, separated by a counterexample. The winning radii form a disconnected set.']
  ];

  function explain() {
    if (guided) return;
    let title, text;
    const pct = Number(radius.value);
    if (pct <= 10) {
      title = 'Small hole · second tone wins';
      text = 'For every inner radius up to 0.10, the proof singles out the second positive level as the unique minimum above the first. As the hole closes, its surplus tends to 0.667909…';
    } else if (pct === 50) {
      title = 'Half radius · a counterexample';
      text = 'At energy 39.5 the surplus is smaller than at the second tone by more than 1/32. The proof needs only this one competitor. It leaves the exact minimum here open.';
    } else if (pct >= 97) {
      title = 'Thin ring · the second tone returns';
      text = 'The proof covers every radius from 25/26 up to 1, excluding 1. Since the half-radius ring behaves differently, the winning radii cannot form one interval.';
    } else {
      title = 'Between the proved ranges';
      text = 'Compare the two white markers on the chart. A smaller gap at 39.5 suggests a competing energy. A win at the second tone against one marker cannot settle the all-energy question.';
    }
    byId('cue').textContent = title;
    byId('caption').textContent = text;
  }

  function update() {
    const a = Number(radius.value) / 100;
    const j = Number(radial.value);
    angular.min = j ? '0' : '1';
    if (!j && +angular.value === 0) angular.value = '1';
    const m = Number(angular.value);
    if (!spectrum || a !== spectrum.a) spectrum = solve(a);
    const order = spectrum.orders[m];
    mode = order.values[j];
    profile = eigenvector(order.fine, j, mode.row);
    driver.update(a, m, profile);
    byId('r-label').textContent = two(a);
    radius.setAttribute('aria-valuetext',two(a)+' of the outer radius');
    byId('m-label').textContent = m;
    preset.forEach(btn => btn.setAttribute('aria-pressed',String(btn.dataset.r === radius.value)));
    byId('shape').textContent = 'm = ' + m + ', j = ' + j;
    byId('shape-description').textContent = 'Inner radius ' + two(a) + ', ' + m + ' nodal diameters, ' + j + ' interior nodal circles. Estimated energy ' + natural.format(mode.estimate) + '.';
    byId('eigenvalue').textContent = '≈ ' + natural.format(mode.estimate);
    const b = spectrum.area;
    const s = 3 - b * spectrum.second;
    const v = spectrum.count - b * 39.5;
    byId('val-second').textContent = s.toFixed(3);
    byId('val-fixed').textContent = v.toFixed(3);
    byId('val-second').classList.toggle('lower', s < v);
    byId('val-fixed').classList.toggle('lower', v < s);
    byId('formula-second').textContent = '3 − ' + (b * spectrum.second).toFixed(3) + ' at E ≈ ' + spectrum.second.toFixed(3);
    byId('formula-fixed').textContent = spectrum.count + ' − ' + (b * 39.5).toFixed(3) + ' at E = 39.5';
    countChart(spectrum);
    explain();
    request();
  }

  function draw() {
    fit(canvas);
    const scale = Math.min(canvas.width*.43, (canvas.height - 2 * 59 * Math.min(window.devicePixelRatio || 1, 2))*.455/(Math.sin(tilt)+.245*Math.cos(tilt)));
    driver.draw(yaw,tilt,scale,Math.cos(osc));
  }

  function request() {
    dirty = true;
    if (!frame && inView && !document.hidden) frame = requestAnimationFrame(tick);
  }
  function tick(now) {
    frame = 0;
    if (!inView || document.hidden) {last=0;return;}
    if (!dirty && now-last < 1000/35) {
      frame = requestAnimationFrame(tick);
      return;
    }
    const dt = last ? Math.min(.15,(now - last) / 1000) : 0;
    last = now;
    if (running) osc = (osc + dt*2.95) % (2*pi);
    if (guided) {
      seconds += dt;
      if (!reduced.matches) yaw += dt*.15;
      if (seconds >= 45) {
        finish(true);
      } else {
        progress.value = seconds;
        if (index+1 < steps.length && steps[index+1][0] <= seconds) {
          index++;
          const [,pct,m,j,title,text] = steps[index];
          radius.value = pct;
          radial.value = j;
          angular.min = j ? '0' : '1';
          angular.value = m;
          byId('cue').textContent = (index+1) + ' / ' + steps.length + ' · ' + title;
          byId('caption').textContent = text;
          update();
        }
      }
    }
    dirty = false;
    draw();
    if (!frame && (running || guided)) frame = requestAnimationFrame(tick);
    if (!frame) last = 0;
  }

  function finish(complete = false) {
    guided = false;
    tour.textContent = complete ? 'Replay tour' : 'Play tour · 45 s';
    tour.setAttribute('aria-pressed','false');
    progress.hidden = true;
    explain();
    if (complete) {
      byId('cue').textContent = 'Three radii · two different answers';
      byId('caption').textContent = 'The second tone wins for small holes, loses at half radius and wins on thin rings. The proof leaves the precise transition points open. Try changing the radius.';
    }
    request();
  }
  function setRunning(next) {
    running = next;
    if (!next && Math.abs(Math.cos(osc)) < .14) osc = 0;
    motion.textContent = next ? 'Pause wave' : 'Play wave';
    request();
  }
  function resetView() {yaw = -.56;tilt = .58;request();}

  tour.addEventListener('click', () => {
    if (guided) {finish();return;}
    resetView();
    guided = true;
    index = -1;
    seconds = 0;
    last = 0;
    progress.value = 0;
    progress.hidden = false;
    tour.textContent = 'Stop tour';
    tour.setAttribute('aria-pressed','true');
    request();
  });
  byId('home').addEventListener('click', resetView);
  motion.addEventListener('click', () => setRunning(!running));
  byId('second').addEventListener('click', () => {
    if (guided) finish();
    radial.value = '0';
    angular.value = '2';
    update();
  });
  for (const btn of preset) btn.addEventListener('click', () => {
    if (guided) finish();
    radius.value = btn.dataset.r;
    update();
  });
  for (const control of [radius,angular,radial]) control.addEventListener('input', () => {
    if (guided) finish();
    update();
  });
  let drag = null;
  canvas.addEventListener('pointerdown', event => {
    if (drag || event.button !== 0) return;
    drag = {x:event.clientX, y:event.clientY, yaw, tilt, pointer:event.pointerId};
    canvas.setPointerCapture(event.pointerId);
  });
  canvas.addEventListener('pointermove', event => {
    if (!drag || event.pointerId !== drag.pointer) return;
    yaw = drag.yaw + (event.clientX - drag.x) * .011;
    tilt = clamp(drag.tilt + (event.clientY - drag.y) * .009, .13, pi/2);
    request();
  });
  canvas.addEventListener('lostpointercapture', () => {drag=null;});
  canvas.addEventListener('keydown', event => {
    if (event.key === 'ArrowLeft') yaw -= .13;
    else if (event.key === 'ArrowRight') yaw += .13;
    else if (event.key === 'ArrowUp') tilt += .11;
    else if (event.key === 'ArrowDown') tilt -= .11;
    else if (event.key === 'Home') resetView();
    else return;
    event.preventDefault();
    tilt = clamp(tilt, .13, pi/2);
    request();
  });
  canvas.addEventListener('webglcontextlost', event => event.preventDefault());
  canvas.addEventListener('webglcontextrestored', () => {
    driver = renderer();
    update();
  });
  reduced.addEventListener('change', () => setRunning(!reduced.matches));
  document.addEventListener('visibilitychange', () => {last=0; request();});
  if ('IntersectionObserver' in window) {
    const watcher = new IntersectionObserver(records => {
      inView = records[0].isIntersecting;
      last = 0;
      if (inView) request();
    });
    watcher.observe(document.querySelector('main'));
  }
  const observer = new ResizeObserver(() => {countChart(spectrum);request();});
  observer.observe(canvas);
  observer.observe(chart);
  setRunning(running);
  update();
})();
