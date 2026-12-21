// Copyright 2026 HopperLabs, MIT. Render the same 3D geometry as the offline study.
// node render.mjs STUDY_DIRECTORY OUTPUT_DIRECTORY [--samples]
// Requires Node 22+, Playwright with its Chromium build, and ffmpeg with libx264.
import { createRequire } from 'node:module';
import { readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const { chromium } = createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE || 'playwright');
const [input, output, mode] = process.argv.slice(2);
if (!input || !output) throw Error('Expected study and output directories');
const meta = JSON.parse(readFileSync(join(input,'film.json'),'utf8'));
const { id, steps, duration } = meta;
const box = { width: 1440, height: 810 };
const fps = 24;
const samples = mode === '--samples';
const frames = duration * fps;
const out = name => join(output,name);
mkdirSync(output, {recursive:true});
const timestamp = t => new Date(t*1000).toISOString().slice(11,23);
const captions = steps.map(([t,heading,text],i) =>
  timestamp(t)+' --> '+timestamp(steps[i+1]?.[0] ?? duration)+'\n'+heading+'\n'+text+'\n').join('\n');
writeFileSync(out('captions.vtt'),'WEBVTT\n\n'+captions);
const browser = await chromium.launch({args:['--enable-unsafe-swiftshader']});
let encoder;
try {
 const page = await browser.newPage({viewport:box, reducedMotion:'no-preference',locale:'en-US'});
 const errors = [];
 page.on('pageerror',e=>errors.push(e.message));
 await page.route(/^https?:\/\//,r=>r.abort());
 // Select a time in the unmodified interactive simulation without relying on
 // wall-clock rendering speed. Keep all drawing and label computations active.
 await page.addInitScript(()=>{
    let now=1000, serial=1;
    const queue=new Map();
    window.requestAnimationFrame=f=>{const n=++serial;queue.set(n,f);return n};
    window.cancelAnimationFrame=n=>queue.delete(n);
    window.advance=t=>{
      now=1000+t*1000;
      const callbacks=[...queue.values()];queue.clear();
      for(const f of callbacks)f(now);
    };
    Object.defineProperty(performance,'now',{value:()=>now});
 });
 await page.goto(pathToFileURL(resolve(input,'exhibit/index.html')).href);
 const model={width:'#bw-gl,#bw-text',annulus:'#wave',surface:'#map',entropy:'#entropy-lab .ec-canvas canvas'}[id];
 if (!model) throw Error('Unknown study');
 await page.addStyleTag({content:`
  html,body{margin:0!important;width:1440px;height:810px;overflow:hidden!important;color:#eef7fb!important;
   background:#071320!important;font:24px/1.42 system-ui,sans-serif!important;font-variant-numeric:tabular-nums!important}
  main{visibility:hidden!important;position:relative;z-index:2}
  `+model+`{visibility:visible!important;position:fixed!important;inset:119px auto auto 47px!important;display:block!important;width:778px!important;height:526px!important;z-index:8!important;border-radius:28px}
  #entropy-lab .ec-canvas canvas{top:148px!important;height:462px!important}
  #screen,#frame{position:fixed;inset:0;pointer-events:none}
  #screen{z-index:0;background:radial-gradient(ellipse at 72% 24%,#0e2435,transparent 75%)}
  #screen div{position:absolute;left:44px;top:115px;width:785px;height:538px;border:1px solid #28445b;border-radius:28px;
   background:radial-gradient(ellipse at 50% 44%,#163d56,#0d2337 58%,#0a1c2f)}
  #frame{z-index:5;color:#f3f8ff;line-height:1.3;font-weight:500}
  #frame div{position:absolute}
  #f-brand{top:43px;left:46px;font-weight:720;letter-spacing:-1px;font-size:27px}
  #f-brand b{color:#63e9d4;font-weight:500}
  #f-field{right:55px;top:48px;font-size:18px;color:#a9c4d7;letter-spacing:3.7px;text-transform:uppercase;font-weight:650}
  #f-id{top:140px;left:72px;font-size:17px;color:#b3ccdc;letter-spacing:.4px}
  #f-key{top:602px;left:72px;font-size:18px;color:#c7d9ea;white-space:pre}
  #f-title{left:883px;width:500px;top:131px;font-size:22px;font-weight:620;color:#63e9d4;letter-spacing:-.45px}
  #f-cue{left:883px;width:493px;top:188px;font-size:53px;font-weight:610;line-height:1.055;letter-spacing:-2.5px;text-wrap:balance}
  #f-words{left:884px;top:332px;width:495px;font-weight:440;font-size:26px;line-height:1.36;color:#cadbeb;letter-spacing:-.28px;text-wrap:pretty}
  #f-stat{top:576px;left:884px;font-size:31px;color:#ffc781;font-weight:620;letter-spacing:-.74px;white-space:pre}
  #f-basis{top:624px;left:885px;text-transform:uppercase;letter-spacing:2px;font-size:15px;font-weight:650;color:#b7cbdc}
  #f-bottom{left:46px;right:52px;height:4px;top:700px;border-radius:2px;background:#263c50}
  #f-bar{height:4px;top:0;left:0;background:#63e9d4;border-radius:2px}
  #f-path{top:734px;left:46px;color:#bbd0e1;font-size:19px}
  #f-number{top:734px;right:52px;font-size:19px;color:#bbd0e1}
 `});
 await page.evaluate(data=>{
   const $=s=>document.querySelector(s);
   const value=s=>$(s).textContent.trim();
   const model={width:'.bw-scene',surface:'.globe',annulus:'.stage',entropy:'.ec-canvas'}[data.id];
   document.body.insertAdjacentHTML('beforeend','<div id="screen"><div></div></div><div id="frame"></div>');
   for(const id of ['brand','field','id','key','title','cue','words','stat','basis','bottom','path','number']){
      const d=document.createElement('div');d.id='f-'+id;$('#frame').append(d);
   }
   $('#f-brand').innerHTML='Hopper <b>Math</b>';
   $('#f-bottom').innerHTML='<div id="f-bar"></div>';
   const set=(id,text)=>{const el=$('#f-'+id);if(el.textContent!==text) el.textContent=text};
   set('field',data.field);set('id',data.label);set('key',data.legend);set('title',data.title);
   set('path','math.hopperlabs.ai/results/'+data.id+'/');
   window.scrollTo(0,0);
   const stats={
     width:()=>[value('#bw-minority')+'    /    '+$('#bw-example').value+' jobs','Minority share of all schedules'],
     surface:()=>[value('#n')+' stops    ·    '+value('#m')+' links',value('#f')+' faces on the sphere'],
     entropy:()=>[value('[data-value]')+' bits    /    '+value('[data-r]'),'Worst case    /    Correlation cap'],
     annulus:()=>[value('#val-second')+'    /    '+value('#val-fixed'),'Surplus at tone two    /    At energy 39.5']
   };
   // Interactions with the same input handlers drive the same solution as in the browser.
   window.begin=()=>{$('[data-tour]').click();window.scrollTo(0,0)};
   window.record=t=>{
     window.advance(t);
     window.advance(t);
     const j=data.steps.findLastIndex(([start])=>start<=t);
     const [,title,copy]=data.steps[j];
     set('cue',title);set('words',copy);set('number','Chapter '+(j+1)+' of '+data.steps.length);
     if(data.id==='annulus')set('id','Inner radius '+value('#r-label')+'     /     '+value('#shape'));
     if(data.id==='width')set('key',value('#bw-schedule'));
     if(data.id==='surface')set('key',value('#n')==='140'?'Polar sphere':'Split dodecahedron');
     if(data.id==='entropy')set('id',$('[data-k][aria-pressed="true"]').dataset.k+' inputs    /    '+value('[data-average]'));
     const [stat,basis]=stats[data.id]();
     set('stat',stat);set('basis',basis);
     $('#f-bar').style.width=(100*t/data.duration)+'%';
     const bottom=id=>$('#f-'+id).getBoundingClientRect().bottom;
     if(bottom('cue')>330||bottom('words')>572||$('#f-stat').getBoundingClientRect().right>1400)
        throw Error('Frame layout overflow at '+t+'s');
     if(!$(model).querySelector('canvas') && data.id!=='annulus')throw Error('Drawing missing');
   };
 },meta);
 await page.waitForTimeout(220);
 await page.evaluate(()=>{window.advance(0);window.begin()});
 if(id==='entropy'){
   await page.mouse.move(430,365);await page.mouse.down();
 }
 let encoded;
 if(!samples){
   encoder=spawn('ffmpeg',['-hide_banner','-loglevel','error','-n','-f','image2pipe','-framerate',String(fps),
     '-i','pipe:0','-an','-c:v','libx264','-threads','3','-crf','17','-preset','medium','-pix_fmt','yuv420p',
     '-movflags','+faststart','-metadata','title='+meta.title,'-metadata','artist=HopperLabs',out('film.mp4')],
     {stdio:['pipe','ignore','inherit']});
   encoded=once(encoder,'exit');
 }
 const sampleNumbers=new Set(steps.map(([start])=>(start+2)*fps));
 const posterNumber={width:23,entropy:14,surface:8,annulus:16}[id]*fps;
 for(let i=0;i<frames;i++){
   const sample=sampleNumbers.has(i);
   if(samples && !sample && i!==posterNumber && i%3)continue;
   if(id==='entropy')await page.mouse.move(430+31*Math.sin(i/fps*.28),365+15*Math.sin(i/fps*.37));
   await page.evaluate(t=>window.record(t),i/fps);
   if(errors.length) throw Error(errors.join('\n'));
   if(samples&&!sample&&i!==posterNumber)continue;
   if(i===posterNumber) {
     await page.screenshot({type:'jpeg',quality:94,path:out('poster.jpg')});
     await page.evaluate(()=>{document.querySelector('#frame').hidden=true});
     await page.screenshot({type:'jpeg',quality:90,path:out('figure.jpg'),clip:{x:59,y:128,width:756,height:512}});
     await page.evaluate(()=>{document.querySelector('#frame').hidden=false});
   }
   if(samples){
     if(sample)await page.screenshot({type:'png',path:out('frame-'+i/fps+'.png')});
   }else{
     const data=await page.screenshot({type:'png'});
     if(!encoder.stdin.write(data))await once(encoder.stdin,'drain');
   }
   if(sample)console.log(id,'chapter at',i/fps,'s');
 }
 if(encoder){
   encoder.stdin.end();
   const [code]=await encoded;
   if(code!==0)throw Error('Video encoder failed with code '+code);
 }
} finally {
 if (encoder && encoder.exitCode===null) encoder.kill();
 await browser.close();
}
