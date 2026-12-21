/* One lamp, two hidden settings. MIT, HopperLabs, 2026.
   A classic script for an offline exhibit. No dependencies or network use.
   The tableau uses decimal trigonometry and a numerical minimizer.
   check.py evaluates independent rational bounds for the same experiment. */
(() => {
  "use strict";
  const root = document.querySelector("#entropy-lab");
  if (!root || root.dataset.ready === "yes") return;
  root.dataset.ready = "yes";
  const one = selector => root.querySelector(selector);
  const many = selector => Array.from(root.querySelectorAll(selector));
  const clamp = (x, lo, hi) => Math.max(lo, Math.min(hi, x));
  const lagrange = (a, b, t) => a + (b - a) * t;
  const fraction = (x, digits = 2) => Number((100 * clamp(x, 0, 1)).toFixed(digits)) + "%";
  const format = x => x.toFixed(6);
  const mixes = { fair: [3 / 4, 1 / 8], balanced: [1 / 3, 1 / 3], off: [1 / 8, 5 / 8] };
  const state = { r: .5, k: 3, mix: "fair", gap: false, yaw: .23, elevation: .55 };
  const defaultView = { ...state };
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");

  // x is the fair share, y the always-off share. Under the shared coin,
  // a word earns one bit exactly when it has a fair input and no always-on input.
  function reward(x, y, k) {
    return (x + y) ** k - y ** k;
  }
  function solve(p, q, r, k) {
    const alpha = q / (1 - p), L = (1 - q) / p;
    const U = r * p * (1 - p), gamma = alpha * (L - alpha);
    const variance = t => U * gamma / ((t - alpha) ** 2 + gamma);
    // The target is convex in variance. Its slope changes sign once.
    // t runs backwards. The clipping point needs the derivative from the left.
    function derivative(t) {
      const v = variance(t);
      const a = p + v / p, b = q - t * v / p;
      if (b < 0) return 1;
      const fa = (k * (a + b) ** (k - 1) - reward(a, b, k) / a) / a;
      const fb = k * ((a + b) ** (k - 1) - b ** (k - 1)) / a;
      return fa - fb * (t * t - alpha * L) / (2 * (t - alpha));
    }
    let low = alpha, t = L;
    if (r > 0 && r < 1 && derivative(L) < 0) {
      for (let j = 0; j < 50; ++j) {
        const mid = (low + t) / 2;
        if (derivative(mid) > 0) low = mid;
        else t = mid;
      }
    }
    const u = Math.min(variance(t), p * q / t);
    const a = p + u / p, b = Math.max(0, q - t * u / p);
    const weight = p / a;
    return {
      score: weight * reward(a, b, k),
      atoms: [[weight, a, b], [1 - weight, 0, q + t * p]]
    };
  }

  // A feasible trial law from Theorem 2, at p=3/4, q=1/8 and k=3 only.
  function trial(r) {
    const p = .75, q = .125, d = (1 - r) / 30, t = 7 / 6 + d;
    const M = 28 / 3 + 16 * d + 12 * d * d;
    const u = p + r / M, z = q - t * r / M;
    const h = 1 / (8 * t), j = 6 * r * t / M;
    const score = (j * reward(p + h, 0, 3) + h * reward(p - j, q + t * j, 3)) / (h + j);
    return { estimate: p * (u * u + 3 * u * z + 3 * z * z), score };
  }

  // A single editable word illustrates the shared-coin rule independently
  // of the adversary's mixture. Both outcomes can be explored on demand.
  const switches = [0, 0, 2];
  let heads = false;
  function lamp() {
    const names = ["Fair", "Always on", "Always off"];
    const live = switches.map(v => v === 1 || (v === 0 && heads));
    const uncertain = switches.includes(0) && !switches.includes(1);
    const lit = live.some(Boolean);
    switches.forEach((v, i) => {
      const control = one('[data-switch="' + i + '"]');
      control.textContent = names[v];
      control.setAttribute("aria-label", "Input " + (i + 1) + ", " + names[v] +
        ", currently " + (live[i] ? "on" : "off") + ". Change to " + names[(v + 1) % 3]);
      control.dataset.on = String(live[i]);
      one('[data-wire="' + i + '"]').dataset.on = String(live[i]);
    });
    one(".ec-wiring").dataset.lit = String(lit);
    one("[data-coin]").textContent = "Flip coin · " + (heads ? "Heads" : "Tails");
    one("[data-word-readout]").textContent = "Lamp " + (lit ? "on" : "off") +
      (uncertain ? " · 1 bit before the flip" : " · 0 bits, the coin changes nothing");
  }
  many("[data-switch]").forEach(button => button.addEventListener("click", () => {
    const i = Number(button.dataset.switch);
    switches[i] = (switches[i] + 1) % 3;
    lamp();
  }));
  one("[data-coin]").addEventListener("click", () => { heads = !heads; lamp(); });
  lamp();

  const canvas = one("canvas");
  const ctx = canvas.getContext("2d");
  const slab = document.createElement("canvas");
  const ground = slab.getContext("2d");
  const usable = !!ctx && !!ground;
  if (!usable) {
    canvas.hidden = true;
    one(".ec-no-canvas").hidden = false;
    many("[data-camera]").forEach(button => { button.hidden = true; });
  }
  let chart, lastField = "", projection, pendingFrame = 0;
  const aqua = "#64ebd5", white = "#eef8ff", amber = "#ffbf72";

  // Vertices of an equilateral probability triangle. The third coordinate
  // is an actual entropy in bits, displayed with a vertical scale factor.
  function basis(x, y, h) {
    return [(x - y) * Math.sqrt(3) / 2, 1 - 1.5 * (x + y), .77 * h];
  }
  function camera(w, h, yaw, elevation, k) {
    const ca = Math.cos(yaw), sa = Math.sin(yaw);
    const ce = Math.cos(elevation), se = Math.sin(elevation);
    function raw(x, y, z) {
      const [a, b, c] = basis(x, y, z);
      const d = a * sa + b * ca;
      return [a * ca - b * sa, d * se - c * ce, d * ce + c * se];
    }
    const points = [[1, 0, 0], [0, 1, 0], [0, 0, 0]].map(p => raw(...p));
    for (let i = 0; i <= 28; ++i) {
      const x = i / 28, y = 1 - x;
      points.push(raw(x, y, reward(x, y, k)), raw(x, 0, x ** k));
    }
    const xs = points.map(p => p[0]), ys = points.map(p => p[1]);
    const xMin = Math.min(...xs), xMax = Math.max(...xs);
    const yMin = Math.min(...ys), yMax = Math.max(...ys);
    const small = w < 420;
    const scale = Math.min((w - (small ? 71 : 116)) / (xMax - xMin),
      (h - (small ? 52 : 75)) / (yMax - yMin));
    const ox = w / 2 - scale * (xMin + xMax) / 2;
    const oy = h / 2 - scale * (yMin + yMax) / 2 + 1;
    return (x, y, z) => {
      const [u, v, depth] = raw(x, y, z);
      return [ox + u * scale, oy + v * scale, depth];
    };
  }
  function path(c, pts, color, size = 1, dashed = false) {
    c.beginPath();
    c.moveTo(pts[0][0], pts[0][1]);
    for (const p of pts.slice(1)) c.lineTo(p[0], p[1]);
    if (dashed) c.setLineDash([4, 4]);
    c.lineWidth = size;
    c.strokeStyle = color;
    c.stroke();
    if (dashed) c.setLineDash([]);
  }
  function polygon(c, vertices, color, edge = false) {
    c.beginPath();
    c.moveTo(vertices[0][0], vertices[0][1]);
    for (let j = 1; j < vertices.length; ++j) c.lineTo(vertices[j][0], vertices[j][1]);
    c.closePath();
    c.fillStyle = color;
    c.fill();
    if (edge) {
      c.strokeStyle = color;
      c.lineWidth = .85;
      c.stroke();
    }
  }
  function dot(c, point, radius, color, ring, width = 1.5) {
    c.beginPath();
    c.arc(point[0], point[1], radius, 0, 2 * Math.PI);
    c.fillStyle = color;
    c.fill();
    if (ring) {
      c.strokeStyle = ring;
      c.lineWidth = width;
      c.stroke();
    }
  }
  const ramp = [[21, 51, 107], [37, 97, 155], [20, 145, 164], [55, 203, 181], [169, 247, 210]];
  function pigment(h, x, y) {
    const t = Math.pow(clamp(h, 0, 1), .68) * (ramp.length - 1);
    const i = Math.min(ramp.length - 2, Math.floor(t));
    const light = .78 + .16 * x + .12 * y + .08 * Math.cos(4 * y);
    const parts = ramp[i].map((v, j) => Math.round(lagrange(v, ramp[i + 1][j], t - i) * light));
    return "rgb(" + parts.join(",") + ")";
  }

  // Cache the projection and the solid. Moving the cap only redraws the
  // small overlay. Every vertex is recomputed when the arity or view changes.
  function renderField(w, h, dpr) {
    const k = state.k, c = ground;
    projection = camera(w, h, state.yaw, state.elevation, k);
    const point = projection;
    const onSurface = (x, y) => point(x, y, reward(x, y, k));
    slab.width = canvas.width;
    slab.height = canvas.height;
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
    c.lineJoin = "round";
    const floor = [point(0, 0, 0), point(1, 0, 0), point(0, 1, 0)];
    // A faint reference grid underneath the simplex.
    c.save();
    c.shadowBlur = 42;
    c.shadowColor = "#051225";
    polygon(c, floor, "#081b30");
    c.restore();
    for (let j = 0; j <= 10; ++j) {
      const s = j / 10;
      const a = point(s, 0, 0), b = point(0, s, 0), e = point(s, 1 - s, 0);
      path(c, [a, b], "#244159", .9);
      path(c, [a, e], "#244159", .9);
      path(c, [point(0, s, 0), point(1 - s, s, 0)], "#244159", .9);
    }
    path(c, [...floor, floor[0]], "#50758d", 1.5);
    path(c, [floor[1], onSurface(1, 0)], "#73a9c2", 1, true);

    const n = w < 420 ? 36 : 54, vertices = [], faces = [];
    for (let i = 0; i <= n; ++i) {
      vertices.push([]);
      for (let j = 0; i + j <= n; ++j) {
        const x = i / n, y = j / n, z = reward(x, y, k);
        vertices[i].push({ x, y, z, at: point(x, y, z) });
      }
    }
    function face(a, b, d) {
      faces.push({ a, b, d, depth: a.at[2] + b.at[2] + d.at[2] });
    }
    for (let i = 0; i < n; ++i) {
      for (let j = 0; j < n - i; ++j) {
        face(vertices[i][j], vertices[i + 1][j], vertices[i][j + 1]);
        if (i + j + 1 < n) face(vertices[i + 1][j], vertices[i + 1][j + 1], vertices[i][j + 1]);
      }
    }
    faces.sort((a, b) => a.depth - b.depth);
    for (const {a, b, d} of faces) {
      const color = pigment((a.z + b.z + d.z) / 3, (a.x + b.x + d.x) / 3, (a.y + b.y + d.y) / 3);
      polygon(c, [a.at, b.at, d.at], color, true);
    }
    // Every grid line follows the analytic surface. Extra contour lines
    // are intersections with horizontal planes at tenths of a bit.
    const sample = fn => Array.from({ length: 65 }, (_, i) => fn(i / 64));
    for (let i = 0; i < 12; ++i) {
      const u = i / 12, g = i === 0 ? "#9aefef" : "rgba(176,238,247,.29)";
      path(c, sample(t => onSurface(t * (1 - u), u)), g, i === 0 ? 1.35 : .7);
      path(c, sample(t => onSurface(u, t * (1 - u))), g, i === 0 ? 1.35 : .7);
      path(c, sample(t => onSurface(t * (1 - u), (1 - t) * (1 - u))), g, i === 0 ? 1.35 : .7);
    }
    for (let i = 1; i < 10; ++i) {
      const z = i / 10, maxY = (1 - z) ** (1 / k);
      path(c, sample(t => {
        const y = maxY * t;
        return point((z + y ** k) ** (1 / k) - y, y, z);
      }), i === 5 ? "rgba(236,255,246,.72)" : "rgba(218,255,245,.36)", i === 5 ? 1.2 : .75);
    }
    for (const v of floor) dot(c, v, 2.4, "#a6d2e2");
  }

  function overlay(c, w, h, data) {
    const point = projection, small = w < 430;
    const { p, q, solution, independent } = data;
    const points = solution.atoms.map(([, x, y]) => point(x, y, reward(x, y, state.k)));
    const center = point(p, q, solution.score), base = point(p, q, 0);
    const far = point(p, q, independent);
    const active = state.r > 0;
    const vertices = [
      [point(1, 0, 1), "Fair"],
      [point(0, 1, 0), "Always off"],
      [point(0, 0, 0), "Always on"]
    ];
    c.save();
    c.lineJoin = "round";
    path(c, [base, center], "rgba(255,203,139,.84)", 1.35, true);
    dot(c, base, 3.5, "#132638", amber);
    if (active) {
      path(c, points, "rgba(0,21,35,.63)", 4.4);
      path(c, points, white, 1.7);
      path(c, [center, far], "#ffbf72", 1.9);
      dot(c, far, 3.1, "#0e2840", "#ffdeb0", 1.1);
      points.forEach(at => dot(c, at, 4.6, "#0b2738", "#d9fffa", 1.9));
    }
    const [cx, cy] = center;
    const glow = c.createRadialGradient(cx, cy, 0, cx, cy, 22);
    glow.addColorStop(0, "rgba(255,191,114,.75)");
    glow.addColorStop(1, "rgba(255,191,114,0)");
    dot(c, center, 22, glow);
    dot(c, center, 6.1, amber, "#142438", 2);
    dot(c, center, 3.2, "#ffe7b8");

    // Compare the legal trial score on the vertical through the same mean.
    if (state.gap) {
      const comparison = trial(state.r);
      const spot = point(p, q, comparison.score);
      dot(c, spot, 5, "#feaec1", "#311925", 1.5);
    }
    const occupied = [];
    for (const [x, y] of [...points, center]) occupied.push([x - 9, y - 9, x + 9, y + 9]);
    function label(anchor, text, color, preferred, circle) {
      const [x, y] = anchor;
      const fontSize = small ? 11 : 12;
      c.font = "600 " + fontSize + "px system-ui, sans-serif";
      const tw = c.measureText(text).width, pad = circle ? 8 : 4;
      const bw = circle ? 22 : tw + 2 * pad, bh = circle ? 22 : 19;
      const tries = [0, .62, -.62, 1.25, -1.25, 1.88, -1.88, 2.52, -2.52, Math.PI];
      let best = null;
      for (const distance of [15, 27, 39, 60]) {
        for (const angle of tries) {
          const dx = Math.cos(preferred + angle), dy = Math.sin(preferred + angle);
          const u = clamp(x + dx * (distance + bw / 2), bw / 2 + 4, w - bw / 2 - 4);
          const v = clamp(y + dy * (distance + bh / 2), bh / 2 + 4, h - bh / 2 - 4);
          const rect = [u - bw / 2, v - bh / 2, u + bw / 2, v + bh / 2];
          const clashes = occupied.filter(([l, t, r, b]) => l < rect[2] + 3 && t < rect[3] + 3 && r > rect[0] - 3 && b > rect[1] - 3).length;
          const score = clashes * 1000 + distance + Math.abs(angle) * 6;
          if (!best || score < best.score) best = { u, v, rect, score };
        }
      }
      const { u, v, rect } = best;
      occupied.push(rect);
      if (circle) {
        path(c, [[x, y], [u, v]], "rgba(207,247,246,.75)", 1.05);
        dot(c, [u, v], 10.4, "#0b2034", "#9aeedb", 1.1);
      }
      c.textAlign = "center";
      c.textBaseline = "middle";
      c.lineWidth = 3.5;
      c.strokeStyle = "#0d1c30";
      c.strokeText(text, u, v);
      c.fillStyle = color;
      c.fillText(text, u, v);
    }
    for (const [v, text] of vertices) {
      label(v, text, "#cce2ef", Math.atan2(v[1] - h / 2, v[0] - w / 2), false);
    }
    if (active) {
      label(points[0], "A", aqua, 0, true);
      label(points[1], "B", aqua, Math.PI / 2, true);
    }
    c.restore();
  }

  function draw() {
    pendingFrame = 0;
    if (!usable || !chart) return;
    const box = canvas.getBoundingClientRect();
    const w = box.width, h = box.height, dpr = Math.min(2, window.devicePixelRatio || 1);
    if (w < 100 || h < 90) return;
    const key = [w, h, dpr, state.yaw, state.elevation, state.k].join(",");
    if (key !== lastField) {
      canvas.width = Math.round(w * dpr);
      canvas.height = Math.round(h * dpr);
      renderField(w, h, dpr);
      lastField = key;
    }
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.drawImage(slab, 0, 0);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    overlay(ctx, w, h, chart);
  }
  function invalidate() {
    if (!pendingFrame) pendingFrame = requestAnimationFrame(draw);
  }

  const slider = one("#ec-r"), preset = one("#ec-preset");
  const tourButton = one("[data-tour]"), progress = one("[data-progress]");
  const caption = one("#ec-caption"), step = one("[data-step]");
  const initialCaption = caption.textContent;
  const gapButton = one("[data-gap]");
  const guide = [
    ["One hidden setting", "At cap zero, each input type comes from the same fixed mix. With three inputs the lamp keeps about 0.668 bits of uncertainty. Its height is the gold dot."],
    ["Two settings", "Now allow the mix to change between rounds. The adversary can use setting B to force the lamp off. The gold point slides below the surface as that setting gains weight."],
    ["Toward cap one", "Once the cap reaches one, one round in eight is always dark. Other rounds never use an always-off input. The worst-case score is now 27/49 of a bit."],
    ["More inputs", "Try six inputs instead of three. A single always-on input settles the round. Uncertainty shrinks and the high part of the surface narrows."],
    ["A deceptive shortcut", "Back at half cap with three inputs, averaging after a fair first draw gives 0.605918 for a trial law. The true minimum is higher. Compare the numbers below."]
  ];
  let tourFrame = 0, tourStart = 0, elapsed = 0, phase = -1, lastTick = -1;
  function speak(title, text) {
    if (step.textContent !== title) step.textContent = title;
    if (caption.textContent !== text) caption.textContent = text;
  }
  function render() {
    const [p, q] = mixes[state.mix];
    const solution = solve(p, q, state.r, state.k);
    const independent = reward(p, q, state.k);
    chart = { p, q, solution, independent };
    slider.value = String(Math.round(state.r * 100));
    slider.setAttribute("aria-valuetext", state.r.toFixed(2) + " out of 1");
    one("[data-r]").textContent = state.r.toFixed(2);
    one("[data-value]").textContent = format(solution.score);
    one("#ec-reading").textContent = format(independent) + " bits at cap zero";
    one("[data-average]").textContent = fraction(p, 1) + " fair · " + fraction(q, 1) + " off · " + fraction(1 - p - q, 1) + " on";
    preset.value = state.mix;
    for (const button of many("[data-k]")) {
      button.setAttribute("aria-pressed", String(Number(button.dataset.k) === state.k));
    }
    solution.atoms.forEach(([weight, x, y], i) => {
      const row = one('[data-law="' + i + '"]');
      const v = [weight, x, y, 1 - x - y];
      row.querySelectorAll("td").forEach((td, j) => {
        td.textContent = !weight && j ? "—" : fraction(v[j]);
      });
    });
    if (state.gap && !(state.r > 0 && state.r < 1)) state.gap = false;
    gapButton.setAttribute("aria-pressed", String(state.gap));
    gapButton.textContent = state.gap ? "Hide comparison" : "Test the shortcut";
    one("[data-comparison]").hidden = !state.gap;
    if (state.gap) {
      const test = trial(state.r);
      one("[data-estimate]").textContent = test.estimate.toFixed(8);
      one("[data-minimum]").textContent = solution.score.toFixed(8);
      one("[data-trial]").textContent = test.score.toFixed(8);
      one("[data-gap-result]").textContent = "The estimate falls " +
        (solution.score - test.estimate).toFixed(8) +
        " bits below the minimum. The trial itself obeys the cap and scores above the minimum. Even valid averages can lose information.";
    }
    if (phase < 0) {
      if (state.gap) speak("Averaging loses information", "The pink point is a different legal mixture’s true score. Its average-based estimate falls below the gold minimum. Compare the rounded values at any interior cap in the panel below.");
      else if (!state.r) speak("One fixed setting", "At cap zero the input proportions cannot vary between rounds. One setting suffices and the gold point sits directly on the surface.");
      else speak("Read the plot", initialCaption);
    }
    invalidate();
  }
  function cancelTour() {
    if (tourFrame) cancelAnimationFrame(tourFrame);
    tourFrame = 0;
    elapsed = 0;
    phase = -1;
    lastTick = -1;
    progress.hidden = true;
    tourButton.textContent = "Play tour · 40 s";
  }
  function tick(now) {
    elapsed = Math.max(0, (now - tourStart) / 1000);
    if (elapsed >= 40) {
      cancelTour();
      Object.assign(state, defaultView, { gap: true });
      render();
      speak("Tour complete", "The true minimum at half cap is 30411/50176 bits. Inspect the averaging gap below, then change the cap or the number of inputs.");
      tourButton.textContent = "Replay tour";
      return;
    }
    // A slow stepped sweep allows screen magnification and avoids distracting
    // constant motion. Reduced-motion visitors get one view per chapter.
    const chapter = Math.floor(elapsed / 8);
    const time = reduced.matches ? 1 : clamp((elapsed - 8 * chapter) / 6, 0, 1);
    const blend = time * time * (3 - 2 * time);
    const r = [0, .5 * blend, .5 + .5 * blend, 1, .5][chapter];
    const cent = Math.round(r * 100);
    if (chapter !== phase || cent !== lastTick) {
      phase = chapter;
      lastTick = cent;
      state.r = cent / 100;
      state.k = phase === 3 ? 6 : 3;
      state.mix = "fair";
      state.gap = phase === 4;
      render();
      speak((phase + 1) + " / " + guide.length + " · " + guide[phase][0], guide[phase][1]);
    }
    progress.value = reduced.matches ? chapter * 8 : elapsed;
    tourFrame = requestAnimationFrame(tick);
  }
  function pause() {
    cancelAnimationFrame(tourFrame);
    tourFrame = 0;
    tourButton.textContent = "Resume tour";
  }
  tourButton.addEventListener("click", () => {
    if (tourFrame) { pause(); return; }
    if (phase < 0) {
      Object.assign(state, defaultView);
      elapsed = 0;
      progress.hidden = false;
    }
    tourStart = performance.now() - elapsed * 1000;
    tourButton.textContent = "Pause tour";
    tick(performance.now());
  });
  document.addEventListener("visibilitychange", () => {
    if (document.hidden && tourFrame) pause();
  });
  one("[data-reset]").addEventListener("click", () => {
    cancelTour();
    Object.assign(state, defaultView);
    switches.splice(0, 3, 0, 0, 2);
    heads = false;
    lamp();
    render();
  });
  slider.addEventListener("input", () => {
    cancelTour();
    state.r = Number(slider.value) / 100;
    render();
  });
  preset.addEventListener("change", () => {
    cancelTour();
    state.mix = preset.value;
    state.gap = false;
    render();
  });
  many("[data-k]").forEach(button => button.addEventListener("click", () => {
    cancelTour();
    state.k = Number(button.dataset.k);
    state.gap = false;
    render();
  }));
  gapButton.addEventListener("click", () => {
    cancelTour();
    state.gap = !state.gap;
    if (state.gap) {
      state.k = 3;
      state.mix = "fair";
      if (!state.r || state.r === 1) state.r = .5;
    }
    render();
  });
  function orbit(dx, dy) {
    state.yaw += dx;
    state.elevation = clamp(state.elevation + dy, .20, 1.35);
    invalidate();
  }
  function recenter() {
    state.yaw = defaultView.yaw;
    state.elevation = defaultView.elevation;
    invalidate();
  }
  many("[data-camera]").forEach(button => button.addEventListener("click", () => {
    if (button.dataset.camera === "reset") recenter();
    else orbit(button.dataset.camera === "left" ? -.29 : .29, 0);
  }));
  canvas.addEventListener("keydown", e => {
    const directions = { ArrowLeft: [-.11, 0], ArrowRight: [.11, 0], ArrowUp: [0, .1], ArrowDown: [0, -.1] };
    if (e.key === "Home") { recenter(); e.preventDefault(); }
    else if (Object.hasOwn(directions, e.key)) {
      e.preventDefault();
      orbit(...directions[e.key]);
    }
  });
  let drag = null;
  canvas.addEventListener("pointerdown", e => {
    if (!e.isPrimary || e.button !== 0) return;
    drag = { id: e.pointerId, x: e.clientX, y: e.clientY };
    canvas.setPointerCapture(e.pointerId);
  });
  canvas.addEventListener("pointermove", e => {
    if (!drag || e.pointerId !== drag.id) return;
    orbit((e.clientX - drag.x) * .009, (e.clientY - drag.y) * .006);
    drag.x = e.clientX;
    drag.y = e.clientY;
  });
  for (const event of ["pointerup", "pointercancel", "lostpointercapture"]) {
    canvas.addEventListener(event, () => { drag = null; });
  }
  if (usable && "ResizeObserver" in window) new ResizeObserver(invalidate).observe(canvas);
  window.addEventListener("resize", invalidate);
  render();
})();
