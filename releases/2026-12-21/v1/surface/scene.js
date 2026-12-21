// HopperLabs · MIT. The two spherical maps are generated from face cycles.
// A vertex on a subdivided edge belongs to both incident face boundaries.
(() => {
  "use strict";
  const byId = id => document.getElementById(id);
  const canvas = byId("map");
  const ctx = canvas.getContext("2d");
  const tau = Math.PI * 2;
  const mint = "#64ebd5", sand = "#ffbf72";
  const clamp = (x, a, b) => Math.min(Math.max(x, a), b);
  const unit = v => {
    const norm = Math.hypot(...v);
    return v.map(n => n / norm);
  };
  const mix = (a, b, t) => unit(a.map((n, i) => (1 - t) * n + t * b[i]));
  const key = (a, b) => Math.min(a, b) + "/" + Math.max(a, b);
  const sideKeys = row => row.map((a, i) => key(a, row[(i + 1) % row.length]));
  const intersects = (a, b) => a.filter(v => b.includes(v));

  function build(kind) {
    const points = [], rims = [], chains = new Map(), edges = new Map();
    const polar = kind === "polar";
    const count = polar ? 10 : 5;
    function ring(offset, elevation) {
      const lat = elevation * Math.PI / 180;
      const ids = [];
      for (let i = 0; i < count; i++) {
        const theta = tau * (i + offset) / count;
        ids.push(points.length);
        points.push([Math.sin(theta)*Math.cos(lat), Math.sin(lat), Math.cos(theta)*Math.cos(lat)]);
      }
      return ids;
    }
    function chain(a, b, length) {
      const index = key(a, b);
      if (!chains.has(index)) {
        const path = [a];
        for (let i = 1; i < length; i++) {
          path.push(points.length);
          points.push(mix(points[a], points[b], i / length));
        }
        path.push(b);
        chains.set(index, path);
      }
      const path = chains.get(index);
      if (path.length !== length + 1) throw Error("Inconsistent subdivision");
      return path[0] === a ? path : path.slice().reverse();
    }
    function face(row, lengths) {
      const rim = row.flatMap((a, i) => chain(a, row[(i + 1) % row.length],
        typeof lengths === "number" ? lengths : lengths[i]).slice(0, -1));
      rims.push(rim);
      rim.forEach((a, i) => {
        const b = rim[(i+1)%rim.length], index = key(a,b);
        if (!edges.has(index)) {
          const line = Array.from({length: 11}, (_, j) => mix(points[a], points[b], j/10));
          edges.set(index, {a,b,index,line,uses:0});
        }
        edges.get(index).uses++;
      });
      return rim;
    }
    let first, second;
    if (polar) {
      const P = ring(.5, 61), Q = ring(.5, -61);
      const U = ring(.5, 29), V = ring(.5, -29);
      const L = ring(.165, 0), R = ring(.835, 0);
      face(P, 1); face(Q, 1);
      for (let i = 0; i < count; i++) {
        const j = (i + count - 1) % count;
        face([U[i], R[i], V[i], L[i]], 3);
        const t = face([P[j], P[i], U[i], L[i], R[j], U[j]], [1,1,3,1,3,1]);
        const b = face([Q[j], Q[i], V[i], L[i], R[j], V[j]], [1,1,3,1,3,1]);
        if (i === 0) {first = t; second = b;}
      }
    } else {
      const P = ring(-.25, 52.623), Q = ring(.25, -52.623);
      const X = ring(-.25, 10.812), Y = ring(.25, -10.812);
      face(P, 2); face(Q, 2);
      for (let i = 0; i < count; i++) {
        const j = (i+1) % count;
        const t = face([P[i], P[j], X[j], Y[i], X[i]], 2);
        const b = face([Q[i], Q[j], Y[j], X[j], Y[i]], 2);
        if (i === 0) first = t;
        if (j === 0) second = b;
      }
    }
    const n = points.length, m = edges.size, f = rims.length;
    const north = sideKeys(first), south = sideKeys(second);
    const common = intersects(first, second), shared = intersects(north, south);
    if (n - m + f !== 2 || [...edges.values()].some(e => e.uses !== 2) ||
        common.length !== shared.length + 1 || first.length !== 10 || second.length !== 10) {
      throw Error("Face incidence error");
    }
    // For these two examples specifically, all (2,8,8) copies come from
    // adjacent facial decagons. check.py independently enumerates cycles.
    let s = 0;
    const tens = rims.filter(r => r.length === 10);
    for (let i = 0; i < tens.length; i++) for (let j = i+1; j < tens.length; j++) {
      const a = tens[i], b = tens[j];
      if (intersects(a,b).length === 3 && intersects(sideKeys(a),sideKeys(b)).length === 2) s++;
    }
    if (30*m + 80 !== 37*n + s) throw Error("Incorrect density check");
    const traces = [...edges.values()];
    for (const e of traces) {
      e.route = shared.includes(e.index) ? 3 : north.includes(e.index) ? 1 : south.includes(e.index) ? 2 : 0;
    }
    const nodes = points.map((v,i) => ({
      v, route: common.includes(i) ? 3 : first.includes(i) ? 1 : second.includes(i) ? 2 : 0
    }));
    const fills = [first, second].map(r => r.flatMap((a, i) => {
      const e = edges.get(key(a, r[(i+1)%r.length]));
      return (a === e.a ? e.line : e.line.slice().reverse()).slice(0, -1);
    }));
    return {kind, n, m, f, s, traces, nodes, fills, common: common.length, shared: shared.length};
  }

  const maps = {polar: build("polar"), dodeca: build("dodeca")};
  let model = maps.polar, view = "loops", yaw = -.19, tilt = -.09, scale = 1;
  let drag, frame = 0, boxW, boxH;
  const text = (id, value) => {byId(id).textContent = String(value);};
  const pressed = (id, state) => byId(id).setAttribute("aria-pressed", String(state));
  const words = {
    polar: [
      "One shared link joins two common stops. The highlighted pair reaches 18 distinct vertices.",
      "The polar sphere passes H₁₇. Its smallest connected subgraph containing two loops has 18 vertices.",
      "No correction is needed. All 22 decagons and 10 twelve-sided faces fit the sharp bound exactly.",
      "Switch to the split dodecahedron. Both loops still have ten stops, but now an extra stop is shared."
    ],
    dodeca: [
      "The loops share two links and three stops. Between the outer stops are three routes of lengths 2, 8 and 8.",
      "This 17-stop pair fails H₁₇. Every connected part with at most 16 stops still passes the test.",
      "Each of the original 30 edges now has a midpoint. Each contributes one such pair, so s = 30.",
      "Select Shared path. Count the white stops, then return to the polar sphere and compare."
    ]
  };
  function update() {
    const {kind,n,m,f,s,common} = model;
    for (const id of Object.keys(maps)) pressed(id, kind === id);
    for (const id of ["network","loops","common"]) pressed(id, view === id);
    text("example", kind === "polar" ? "01 / 02" : "02 / 02");
    text("shared", common); text("support", 20-common);
    ["details","criterion","correction"].forEach((id,i) => text(id,words[kind][i]));
    text("n",n); text("m",m); text("f",f);
    const nice = value => value.toLocaleString("en-US");
    text("arithmetic", nice(30*m+80) + " = " + nice(37*n) + " + " + s);
    canvas.setAttribute("aria-label", (kind === "polar" ? "Polar sphere" : "Split dodecahedron") +
      ", " + n + " vertices. " + ({network:"Full network.",loops:"Two ten-stop loops.",common:"Shared path."})[view]);
    drawSoon();
  }
  function size() {
    boxW = canvas.clientWidth; boxH = canvas.clientHeight;
    const factor = Math.min(2.5, window.devicePixelRatio || 1);
    canvas.width = Math.max(1, Math.round(factor * boxW));
    canvas.height = Math.max(1, Math.round(factor * boxH));
    drawSoon();
  }
  function drawSoon() {
    if (!frame) frame = requestAnimationFrame(() => {frame = 0; draw();});
  }
  function draw() {
    if (!ctx || !boxW || !boxH) return;
    ctx.setTransform(canvas.width / boxW,0,0,canvas.height / boxH,0,0);
    ctx.clearRect(0,0,boxW,boxH);
    const cx = boxW*.5, cy = boxH*.497, R = Math.min(boxW*.467, boxH*.455) * scale;
    const sy = Math.sin(yaw), cyaw = Math.cos(yaw), st = Math.sin(tilt), ct = Math.cos(tilt);
    const project = ([x,y,z]) => {
      const u = x*cyaw + z*sy, v = z*cyaw - x*sy;
      return [cx+R*u, cy-R*(y*ct+v*st), v*ct-y*st];
    };
    const circle = (x,y,r) => {ctx.beginPath(); ctx.arc(x,y,r,0,tau);};
    const stroke = (c,w,a=1) => {ctx.lineWidth=w; ctx.strokeStyle=c; ctx.globalAlpha=a; ctx.stroke();};
    const fill = (c,a=1) => {ctx.fillStyle=c; ctx.globalAlpha=a; ctx.fill();};
    ctx.lineCap = "round"; ctx.lineJoin = "round";
    const sz = clamp(R / 166,.77,1.3);
    // Orthographic projection of a unit sphere with a faint rear hemisphere.
    const light = ctx.createRadialGradient(cx-R*.31,cy-R*.45,0,cx,cy,1.02*R);
    light.addColorStop(0,"#224e64"); light.addColorStop(.56,"#12374b");
    light.addColorStop(.94,"#0a243a"); light.addColorStop(1,"#1c4357");
    circle(cx,cy,R); fill(light); stroke("#6596b5",.9,.8);
    circle(cx,cy,R+7); stroke("#729ab0",.8,.23);
    for (let i=0;i<60;i++) {
      const angle=i*tau/60;
      const point = r => [cx+Math.cos(angle)*r, cy+Math.sin(angle)*r];
      ctx.beginPath(); ctx.moveTo(...point(R+7)); ctx.lineTo(...point(R+(i%5===0?13:9)));
      stroke("#98bed3",i%5===0?1:.65,i%5===0?.55:.26);
    }
    if (view !== "network") {
      model.fills.forEach((row,i) => {
        const pts = row.map(project);
        const near = pts.reduce((s,p) => s+p[2],0) / pts.length;
        if (near < .05) return;
        ctx.beginPath();
        pts.forEach(([x,y],n) => n ? ctx.lineTo(x,y) : ctx.moveTo(x,y));
        ctx.closePath();
        fill(i ? sand : mint,clamp(near*1.7,0,1)*(view==="common"?.065:.19));
      });
    }
    const tone = route => route===1?mint:route===2?sand:"#ffffff";
    const focus = route => route && view !== "network" && (view !== "common" || route===3);
    const tracks = [[],[],[],[]];
    for (const edge of model.traces) {
      const pts = edge.line.map(project);
      const on = focus(edge.route);
      for(let i=1;i<pts.length;i++) {
        const a=pts[i-1], b=pts[i], depth=(a[2]+b[2])*.5;
        const group=depth<0?0:on?(edge.route===3?3:2):1;
        tracks[group].push({a,b,depth,route:edge.route});
      }
    }
    for(let bucket=0;bucket<4;bucket++) {
      for(const {a,b,depth,route} of tracks[bucket]) {
        ctx.beginPath(); ctx.moveTo(a[0],a[1]); ctx.lineTo(b[0],b[1]);
        if(bucket===0) stroke(focus(route)?tone(route):"#89aac2",1*sz,focus(route)?.17:.08);
        if(bucket===1) stroke(view==="network"?"#aad6e7":"#9fc4d8",1.43*sz,
          (.44+.48*depth)*(view==="network"?1:.72));
        if(bucket>=2) {
          const width=bucket===3?(view==="common"?7:4.25):3;
          stroke(tone(route),(width+5)*sz,.1);
          stroke(tone(route),width*sz,.94);
        }
      }
    }
    const dots = model.nodes.map(({v,route})=>({xyz:project(v),route})).sort((a,b)=>a.xyz[2]-b.xyz[2]);
    for (const {xyz:[x,y,z],route} of dots) {
      if (z<0) continue;
      const on=focus(route), active=route===3 && on;
      const rad=sz*(on?(active?(view==="common"?6:4.85):3.97):1.68+.93*z);
      if (on) {
        circle(x,y,rad+4*sz); fill(tone(route),.13);
        circle(x,y,rad+1.32*sz); fill("#081323",.98);
      }
      circle(x,y,rad); fill(on?tone(route):"#bde3f1",on?1:(.46+.51*z));
    }
    ctx.globalAlpha=1;
  }

  const reduced = window.matchMedia("(prefers-reduced-motion: reduce)");
  const steps = [
    ["polar","network","Start with a sphere","Each dot is a stop, each link a direct connection. This network has 140 stops, 170 links and 32 faces."],
    ["polar","loops","Trace two loops","Follow the aqua route, then the amber one. Each encloses a face and visits ten stops. They share one white link."],
    ["polar","common","Count once","The shared link has two endpoints. Subtract them once to get 18 different stops. No smaller connected part of this map contains two loops."],
    ["dodeca","network","Split every edge","Start from a dodecahedron with 20 corners. Add one stop on each of its 30 edges. There are now 50 stops and 60 links."],
    ["dodeca","loops","A loop fits one stop sooner","Each former pentagon is now a ten-stop route. Two neighboring routes share three stops, so together they use just 17."],
    ["dodeca","common","Count the extra paths","The white route has two links. The two ways around it have eight links each. All 30 pairs contribute, one per original edge."],
    ["polar","loops","Two exact equalities","The split map needs a correction of 30. This polar sphere needs zero. Both reach the exact bound once the short configurations are counted."]
  ];
  const tour = {playing:false, seconds:0, index:-1, frame:0, last:0};
  function pose() {yaw=-.19; tilt=-.09; scale=1; drawSoon();}
  function showStep(i) {
    const [kind,mode,title,caption] = steps[i];
    model = maps[kind]; view = mode;
    tour.index = i; pose(); update();
    text("step",(i+1)+" / "+steps.length+"   ·   "+title);
    text("caption", caption);
  }
  function setTour(on) {
    tour.playing=on;
    cancelAnimationFrame(tour.frame);
    text("tour", on ? "Pause tour" : tour.seconds>=42 ? "Replay tour" : tour.seconds>0 ? "Resume tour" : "Play tour");
    pressed("tour",on);
    byId("restart").hidden = !on && tour.seconds===0;
    byId("progress").hidden = byId("restart").hidden;
    byId("progress").parentNode.classList.toggle("touring", !byId("restart").hidden);
    if (on) {tour.last=performance.now();tour.frame=requestAnimationFrame(tick);}
  }
  function tick(now) {
    if (!tour.playing) return;
    if (document.hidden) {setTour(false);return;}
    tour.seconds = Math.min(42,tour.seconds+Math.max(0,now-tour.last)/1000);
    tour.last=now;
    const i=Math.min(steps.length-1,Math.floor(tour.seconds/6));
    if (tour.index!==i) showStep(i);
    byId("progress").value=tour.seconds;
    if (!reduced.matches) {
      const a=tour.seconds*tau/6;
      yaw=-.19+Math.sin(a)*(view==="network"?.91:.25);
      tilt=-.09+Math.sin(a*.5)*.18;
      drawSoon();
    }
    if (tour.seconds>=42) {setTour(false);pose();}
    else tour.frame=requestAnimationFrame(tick);
  }
  function start() {tour.seconds=0;showStep(0);byId("progress").value=0;setTour(true);}
  function free() {
    if (tour.playing || tour.index!==-1) {tour.seconds=0;tour.index=-1;setTour(false);}
    text("step","Try a comparison");
    text("caption",words[model.kind][3]);
  }
  byId("tour").addEventListener("click",()=>{
    if(tour.playing) setTour(false);
    else if(tour.seconds>0&&tour.seconds<42) setTour(true);
    else start();
  });
  byId("restart").addEventListener("click",start);
  byId("reset").addEventListener("click",()=>{free();pose();});
  for (const [id,map] of Object.entries(maps)) {
    byId(id).addEventListener("click",()=>{model=map;free();pose();update();});
  }
  for (const id of ["network","loops","common"]) {
    byId(id).addEventListener("click",()=>{view=id;free();update();});
  }
  canvas.addEventListener("pointerdown",e=>{
    if (!e.isPrimary || e.button!==0) return;
    free();
    canvas.setPointerCapture(e.pointerId);
    drag={x:e.clientX,y:e.clientY,initial:yaw,start:tilt,id:e.pointerId};
  });
  canvas.addEventListener("pointermove",e=>{
    if(!drag||e.pointerId!==drag.id)return;
    const factor=3.4/Math.max(150,boxH);
    yaw=drag.initial+(e.clientX-drag.x)*factor;
    tilt=clamp(drag.start-(e.clientY-drag.y)*factor,-1.48,1.48);
    drawSoon();
  });
  canvas.addEventListener("lostpointercapture",()=>{drag=null;});
  canvas.addEventListener("keydown",e=>{
    if (!["ArrowLeft","ArrowRight","ArrowUp","ArrowDown","Home"].includes(e.key)) return;
    e.preventDefault();free();
    if(e.key==="Home") pose();
    else if(e.key==="ArrowLeft"||e.key==="ArrowRight") yaw+=e.key==="ArrowLeft"?-.16:.16;
    else tilt=clamp(tilt+(e.key==="ArrowUp"?.16:-.16),-1.48,1.48);
    drawSoon();
  });
  document.addEventListener("visibilitychange",()=>{if(document.hidden&&tour.playing)setTour(false);});
  if (typeof ResizeObserver==="function") new ResizeObserver(size).observe(canvas);
  else window.addEventListener("resize",size);
  update();size();
})();
