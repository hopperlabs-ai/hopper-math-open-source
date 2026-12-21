// HopperLabs · MIT. All counting is by integer paths. Floating point is for drawing.
(() => {
'use strict';
const root=document.querySelector('#balance-lab'), el=id=>root.querySelector('#bw-'+id);
const c=el('text'), gpu=el('gl'), ctx=c.getContext('2d');
const tour=root.querySelector('[data-tour]'), reduced=matchMedia('(prefers-reduced-motion: reduce)');
const color=['#64ebd5','#ffbf72'], bright=[[.29,.95,.84],[1,.62,.23]];
const dual=w=>[...w].reverse().map(x=>({L:'R',R:'L',M:'P',P:'M'})[x]).join('');
function word(n){
  if(n===5)return 'PLRLM';
  if(n===10)return 'PLPMRLPMRM';
  const f='PLPMRLPMRPLMRPLM'+'RLPMRPLM'.repeat((n-34)/16);
  return f+'RL'+dual(f);
}
// i X jobs have finished at layer k. The strip consists of lo[k]..hi[k].
function model(n){
  const w=word(n), lo=[0],hi=[0];
  for(const letter of w){
    lo.push(lo.at(-1)+Number('LM'.includes(letter)));
    hi.push(hi.at(-1)+Number('PL'.includes(letter)));
  }
  const size=[lo[n],n-lo[n]], layers=()=>Array.from({length:n+1},()=>Array(n+2).fill(0n));
  const f=layers(),b=layers(); f[0][0]=1n; b[n][size[0]]=1n;
  for(let k=1;k<=n;k++)for(let i=lo[k];i<=hi[k];i++)
    f[k][i]=f[k-1][i]+(i?f[k-1][i-1]:0n);
  for(let k=n-1;k>=0;k--)for(let i=lo[k];i<=hi[k];i++)
    b[k][i]=b[k+1][i]+b[k+1][i+1];
  const total=b[0][0], counts=[], needs=size.map(s=>Array(s).fill(0));
  let best=-1n, pair;
  for(let x=1;x<=size[0];x++){
    counts[x]=[];
    for(let y=1;y<=size[1];y++){
      const k=x+y-1; let before=0n;
      for(let i=x;i<=hi[k];i++)before+=f[k][i]*b[k][i];
      counts[x][y]=before;
      if(before===total)needs[1][y-1]=x;
      if(!before)needs[0][x-1]=y;
      const m=before<total-before?before:total-before;
      if(m>best){best=m;pair=[x,y]}
    }
  }
  function schedule(rank){
    let i=0;const jobs=[];
    for(let k=1;k<=n;k++){
      const withX=b[k][i+1];
      if(rank<withX)jobs.push([0,++i]);
      else {rank-=withX;jobs.push([1,k-i])}
    }
    return jobs;
  }
  // Take a path through the opposite event and complete it lexicographically. Track its global rank.
  function reverse(x,y,xWins){
    const k=x+y-1;
    let i=xWins?Math.min(hi[k],x-1):Math.max(lo[k],x),rank=0n;
    for(let t=k;t>0;t--){
      if(f[t-1][i])rank+=b[t][i+1];
      else i--;
    }
    return rank;
  }
  return {n,size,counts,needs,best,pair,total,schedule,reverse};
}
const pretty=n=>n.toLocaleString('en-US');
function fmt(a,b,digits=2){
 const scale=10n**BigInt(digits), rounded=(a*100n*scale+b/2n)/b;
 return String(rounded/scale)+'.'+String(rounded%scale).padStart(digits,'0')+'%';
}
const label=(t,i)=>'XY'[t]+i;
let M,rank=0n,jobs,x=1,y=1,xFirst=true,angle=.34,tilt=.59,selection=[],playing=false,frame,start=0,last=-1;
function pick(a,b){
 x=a;y=b;el('a').value=String(x);el('b').value=String(y);update();
}
function load(n){
 M=model(n);rank=M.total/3n;
 for(const [i,id] of ['a','b'].entries()){
   const s=el(id);s.replaceChildren();
   for(let j=1;j<=M.size[i];j++)s.add(new Option(label(i,j),String(j)));
 }
 el('example').value=String(n);
 const rules=[];
 M.needs.forEach((r,t)=>r.forEach((k,i)=>{if(k && k!==r[i-1])rules.push(label(t,i+1)+' waits for '+label(1-t,k))}));
 el('rules').textContent='Prerequisites beyond crew order (later jobs inherit earlier requirements) — '+rules.join(', ')+'.';
 pick(...M.pair);
}
function update(){
 jobs=M.schedule(rank);
 const a=M.counts[x][y],b=M.total-a,minor=a<b?a:b;
 const idx=(t,j)=>jobs.findIndex(([s,i])=>t===s&&i===j);
 xFirst=idx(0,x)<idx(1,y);
 el('legend').textContent=label(xFirst?0:1,xFirst?x:y)+' comes first here';
 el('schedule').textContent='Schedule '+pretty(rank+1n)+' of '+pretty(M.total);
 el('xname').textContent='X'+x+' first'; el('yname').textContent='Y'+y+' first';
 el('countx').textContent=fmt(a,M.total);el('county').textContent=fmt(b,M.total);
 const meter=el('meter').getContext('2d'), split=Math.round(680*Number(a)/Number(M.total));
 meter.fillStyle=color[1];meter.fillRect(0,0,680,24);meter.fillStyle=color[0];meter.fillRect(0,0,split,24);
 meter.fillStyle='#081323';meter.fillRect(338,0,4,24);
 el('minority').textContent=fmt(minor,M.total,M.n>10?8:2);
 el('message').textContent=(!minor?'Fixed by the rules. ':minor===M.best?'A best pair. ':'A more even pair exists. ')+
    (minor?pretty(minor)+' schedules put the less likely job first.':'Every legal schedule agrees.');
 el('alternate').disabled=!minor;
 el('alternate').textContent=minor?'Find a schedule with '+label(xFirst?1:0,xFirst?y:x)+' first':'Only one order is possible';
 const strip=el('joblist');strip.replaceChildren();
 const mid=Math.min(idx(0,x),idx(1,y)),left=jobs.length>10?Math.min(jobs.length-9,Math.max(0,mid-3)):0;
 const take=jobs.length>10?9:10;
 if(left)strip.append('…');
 for(const [t,i] of jobs.slice(left,left+take)){
   const sp=document.createElement('span');sp.textContent=label(t,i);sp.className=(t?'bw-y':'bw-x')+(i===(t?y:x)?' bw-selected':'');
   strip.append(sp);
 }
 if(left+take<jobs.length)strip.append('…');
 strip.setAttribute('aria-label',jobs.map(([t,i])=>label(t,i)).join(', '));
 if(!playing)caption('Read the route','Follow the white path in schedule order. Choose the two lit jobs, then try to reverse them. The minority share uses every legal schedule, even when the path changes.');
 draw();
}
function caption(a,b){el('cue').textContent=a;el('caption').textContent=b}
// The same orthographic camera feeds the mesh and its accessible overlay.
const add=(a,b)=>a.map((v,i)=>v+b[i]), mul=(a,k)=>a.map(v=>v*k);
const cross=([a,b,c],[x,y,z])=>[b*z-c*y,c*x-a*z,a*y-b*x];
const unit=a=>mul(a,1/(Math.hypot(...a)||1));
let gl=null, program, buffer, view, size, cached='', vertexCount=0;
function setup(){
 cached='';
 try{
  gl=gpu.getContext('webgl',{alpha:true,antialias:true,premultipliedAlpha:false});
  if(!gl)return;
  program=gl.createProgram();
  function shader(type,code){
   const s=gl.createShader(type);gl.shaderSource(s,code);gl.compileShader(s);
   if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error('Shader unavailable');
   gl.attachShader(program,s);
  }
  shader(gl.VERTEX_SHADER,'attribute vec3 pos, normal, tint; uniform mat3 view; uniform vec3 size; varying vec3 n,v; void main(){gl_Position=vec4((view*pos)*size,1.0); n=view*normal; v=tint;}');
  shader(gl.FRAGMENT_SHADER,'precision mediump float; varying vec3 n,v; void main(){vec3 a=normalize(n); float d=max(0.,dot(a,normalize(vec3(-.38,.85,.62)))); float rim=pow(1.-abs(a.z),3.); float s=pow(max(0.,dot(a,normalize(vec3(-.3,.6,1.)))),22.); gl_FragColor=vec4(v*(.48+.56*d)+s*.36+rim*.085,1.);}');
  gl.linkProgram(program);if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error('Program unavailable');
  gl.useProgram(program);buffer=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
  ['pos','normal','tint'].forEach((name,i)=>{const j=gl.getAttribLocation(program,name);gl.enableVertexAttribArray(j);gl.vertexAttribPointer(j,3,gl.FLOAT,false,36,12*i)});
  view=gl.getUniformLocation(program,'view');size=gl.getUniformLocation(program,'size');
  gl.enable(gl.DEPTH_TEST);gl.clearColor(0,0,0,0);
 }catch{gl=null}
}
gpu.addEventListener('webglcontextlost',e=>{e.preventDefault();gl=null;draw()});
gpu.addEventListener('webglcontextrestored',()=>{setup();draw()});
function draw(){
 if(!M)return;
 const width=c.clientWidth,height=c.clientHeight;
 if(!width||!height)return;
 const dpr=Math.min(2,window.devicePixelRatio||1);
 for(const can of [c,gpu]){
   const w=Math.round(width*dpr),h=Math.round(height*dpr);
   if(can.width!==w||can.height!==h){can.width=w;can.height=h}
 }
 ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,width,height);
 const ca=Math.cos(angle),sa=Math.sin(angle),ct=Math.cos(tilt),st=Math.sin(tilt);
 const cam=([u,v,z])=>[ca*u+sa*z,ct*v-st*(ca*z-sa*u),st*v+ct*(ca*z-sa*u)];
 const scale=Math.min((width-36)/(9.8*Math.abs(ca)+4.5*Math.abs(sa)),(height-38)/((9.8*Math.abs(sa)+4.5*Math.abs(ca))*st+ct*2.05));
 const screen=p=>{const [u,v,d]=cam(p);return [width/2+scale*u,height/2-scale*v, d]};
 // Camera motion only changes the uniforms and label positions.
 const key=[M.n,rank,x,y].join('/'), verts=gl&&key!==cached?[]:null;
 function point(p,n,col){
  verts.push(...p,...n,...col);
 }
 function tube(a,b,r,col,k=12){
  if(!verts)return;
  const w=unit(add(b,mul(a,-1))),axis=unit(cross(w,Math.abs(w[1])>.85?[1,0,0]:[0,1,0])),other=cross(w,axis);
  let prev=axis;
  for(let i=1;i<=k;i++){
    const t=i*2*Math.PI/k,next=add(mul(axis,Math.cos(t)),mul(other,Math.sin(t)));
    const s=mul(prev,r),u=mul(next,r),p=add(a,s),q=add(a,u),m=add(b,s),n=add(b,u);
    point(p,prev,col);point(q,next,col);point(m,prev,col);
    point(m,prev,col);point(q,next,col);point(n,next,col);
    point(m,w,col);point(n,w,col);point(b,w,col);
    const d=mul(w,-1);point(p,d,col);point(q,d,col);point(a,d,col);
    prev=next;
  }
 }
 function line(p,q,fill,l=1){
    const a=screen(p),b=screen(q);ctx.strokeStyle=fill;ctx.lineWidth=l;ctx.beginPath();ctx.moveTo(...a.slice(0,2));ctx.lineTo(...b.slice(0,2));ctx.stroke();
 }
 function beam(a,b,r,col,hex){if(gl)tube(a,b,r,col,8);else line(a,b,hex,Math.max(1,2*r*scale))}
 // A thin reference grid under the two raised rails.
 for(let i=-5;i<=5;i++)beam([i,-1,-2.55],[i,-1,2.55],.009,[.09,.23,.31],'#22405a');
 for(let i=-2;i<=2;i++)beam([-5.15,-1,i],[5.15,-1,i],.009,[.09,.23,.31],'#22405a');
 const radius=Math.min(.57,3.85/Math.max(...M.size));
 const loc=(t,i)=>[(i-1)/(M.size[t]-1)*8.45-4.225,t?.07:-.17,t?1.78:-1.78];
 selection=[];
 for(const t of [0,1]){
   const z=loc(t,1)[2];
   for(const shift of [-.22,.22])beam([-4.78,-.68,z+shift],[4.78,-.68,z+shift],.056,[.27,.43,.56],'#5e7d96');
   for(let i=1;i<=M.size[t];i++){
     const p=loc(t,i),on=i===(t?y:x),body=mul(bright[t],on?.95:.43);
     const at=d=>[p[0],d,p[2]], top=p[1]+(on?.48:0);
     tube(at(-.98),at(-.65),radius*1.1,[.075,.16,.24],24);
     tube(at(-.65),at(top-.075),radius,body,28);
     tube(at(top-.075),at(top),radius*1.03,bright[t],28);
     tube(at(top),at(top+.025),radius*.85,[.05,.13,.19],28);
     if(on)tube(at(top+.025),at(top+.08),radius*.65,bright[t],24);
     const pp=screen(at(top+.09));
     selection.push({pp,t,i,on});
     if(!gl){
       line(at(-.95),at(top),on?color[t]:t?'#955828':'#167972',2*radius*scale);
       ctx.beginPath();ctx.ellipse(pp[0],pp[1],radius*scale,radius*scale*st,0,0,2*Math.PI);
       ctx.fillStyle=color[t];ctx.fill();
     }
   }
 }
 const path=jobs.map(([t,i])=>add(loc(t,i),[0,i===(t?y:x)?.75:.37,0]));
 for(let i=1;i<path.length;i++){
    const a=path[i-1],b=path[i];
    const at=t=>add(mul(a,1-t),mul(b,t));
    const r=M.n>10?.014:.035;
    beam(a,b,r,[.94,.98,1],'#d5eafa');
    if(M.n<=10){
      const direction=unit(add(b,mul(a,-1))),side=unit(cross(direction,[0,1,0]));
      for(const f of [-1,1])beam(at(.57),add(add(at(.57),mul(direction,-.17)),mul(side,f*.10)),.028,[1,1,1],'#ffffff');
    }
 }
 if(gl){
  gl.viewport(0,0,gpu.width,gpu.height);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  if(verts){
   gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(verts),gl.STATIC_DRAW);
   vertexCount=verts.length/9;cached=key;
  }
  gl.uniformMatrix3fv(view,false,[ca,st*sa,-ct*sa,0,ct,st,sa,-st*ca,ct*ca]);
  gl.uniform3f(size,2*scale/width,2*scale/height,-1/13);
  gl.drawArrays(gl.TRIANGLES,0,vertexCount);
 }
 selection.sort((a,b)=>a.pp[2]-b.pp[2]);
 const used=[];
 ctx.textAlign='center';ctx.textBaseline='middle';
 for(const {pp:[u,v],t,i,on} of [...selection].sort((a,b)=>Number(b.on)-Number(a.on))){
   if(!on&&M.n>10&&i!==1&&i!==M.size[t])continue;
   const pos=offset=>Math.max(13,Math.min(height-13,v+offset));
   const offset=(ca>0?1:-1)*(t?1:-1)*(12+Math.min(20,radius*scale));
   const h=[offset,offset+Math.sign(offset)*25,-offset,-offset-Math.sign(offset)*25].map(pos)
     .find(h=>!used.some(([a,b])=>Math.abs(a-u)<42&&Math.abs(b-h)<24));
   if(h===undefined)continue;
   ctx.font=(on?'700 ':'500 ')+(width<400?'12px':'14px')+' ui-monospace, monospace';
   ctx.fillStyle=on?color[t]:'#091828f0';
   const w=ctx.measureText(label(t,i)).width+13;
   ctx.beginPath();ctx.roundRect(u-w/2,h-11,w,22,6);ctx.fill();
   ctx.fillStyle=on?'#081323':color[t];ctx.fillText(label(t,i),u,h+1);
   used.push([u,h]);
 }
}
function reset(){angle=.34;tilt=.59;draw()}
function stop(){
 playing=false;cancelAnimationFrame(frame);last=-1;
 el('progress').hidden=true;tour.setAttribute('aria-pressed','false');tour.textContent='Play tour · 42 s';
}
function manual(){if(playing){stop();update()}}
for(const [id,d] of [['next',1n],['prev',-1n]])el(id).onclick=()=>{manual();rank=(rank+M.total+d)%M.total;update()};
el('best').onclick=()=>{manual();pick(...M.pair)};
el('alternate').onclick=()=>{manual();rank=M.reverse(x,y,xFirst);update()};
el('reset').onclick=()=>{manual();reset()};
el('example').onchange=e=>{manual();load(Number(e.target.value))};
for(const id of ['a','b'])el(id).onchange=()=>{manual();pick(Number(el('a').value),Number(el('b').value))};
let drag=null;
c.addEventListener('pointerdown',e=>{manual();drag={x:e.clientX,y:e.clientY,a:angle,t:tilt};c.setPointerCapture(e.pointerId)});
c.addEventListener('pointermove',e=>{
 if(!drag)return;
 angle=drag.a+(e.clientX-drag.x)*.007;
 tilt=Math.max(.18,Math.min(1.46,drag.t+(e.clientY-drag.y)*.007));
 draw();
});
c.addEventListener('pointercancel',()=>{drag=null});
c.addEventListener('pointerup',e=>{
 if(!drag)return;
 const tap=Math.hypot(e.clientX-drag.x,e.clientY-drag.y)<6;drag=null;
 if(!tap)return;
 const rect=c.getBoundingClientRect(), dist=s=>Math.hypot(s.pp[0]+rect.left-e.clientX,s.pp[1]+rect.top-e.clientY);
 const near=selection.slice().reverse().sort((a,b)=>dist(a)-dist(b))[0];
 if(near&&dist(near)<40)pick(near.t?x:near.i,near.t?near.i:y);
});
c.addEventListener('keydown',e=>{
 if(!['Home','ArrowRight','ArrowLeft','ArrowUp','ArrowDown'].includes(e.key))return;
 e.preventDefault();manual();
 if(e.key==='Home')return reset();
 angle+=(e.key==='ArrowLeft'?-.14:e.key==='ArrowRight'?.14:0);
 tilt=Math.min(1.46,Math.max(.18,tilt+(e.key==='ArrowUp'?.10:e.key==='ArrowDown'?-.10:0)));draw();
});
const cues=[
 [5,1,1,'Two crews, five jobs','Read each crew from 1 upwards. Only eight interleavings meet the workshop rules. The white line traces one of them.'],
 [5,3,1,'Some orders cannot flip','X3 must wait for Y1. Its comparison is entirely predictable. The less likely order has zero schedules.'],
 [5,1,1,'A split of five to three','X1 goes first in five schedules. Y1 goes first in the other three. No pair in this example is closer to an even split.'],
 [10,1,1,'Count all the schedules','With ten jobs, 37 of the 106 schedules start with Y1. Trying different schedules changes the route but leaves this fraction fixed.'],
 [34,1,1,'Four uncertain neighbors','On this larger strip, each job has at most four jobs whose relative position can change. The best split is getting closer to the limit.'],
 [50,1,1,'Close, yet always above','The minority share here is about 34.88434604%. An exact proof covers every eligible finite order and gives a sharp lower limit of 34.88434596% (rounded).']
];
function tick(now){
 if(!playing)return;
 // The first frame can carry a timestamp earlier than the click.
 const s=Math.max(0,(now-start)/1000);el('progress').value=s;
 if(s>=42){stop();tour.textContent='Replay tour · 42 s';return}
 const j=Math.floor(s/7);
 if(j!==last){
   last=j;const [n,a,b,title,copy]=cues[j];
   load(n);pick(a,b);caption(title,copy);
 }
 if(!reduced.matches){
   if(j===0||j===3){const next=BigInt(Math.floor(s/1.5))%M.total;if(rank!==next){rank=next;update()}}
   if(now-(tick.drawn||0)>58){angle=.34+.36*Math.sin(s*.44);tilt=.66+.13*Math.sin(s*.37);draw();tick.drawn=now}
 }
 frame=requestAnimationFrame(tick);
}
tour.onclick=()=>{
 if(playing){stop();update();return}
 const box=root.querySelector('.bw-grid').getBoundingClientRect();
 if(box.top>innerHeight*.23 || box.top<0)window.scrollBy({top:box.top-64,behavior:'instant'});
 reset();playing=true;start=performance.now();tour.setAttribute('aria-pressed','true');tour.textContent='End tour';el('progress').hidden=false;tick(start);
};
setup();load(10);
new ResizeObserver(draw).observe(c);
})();
