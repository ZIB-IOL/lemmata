// One call per round on the polygon in Figure 1. The states are computed once.
// Only the drawing interpolates between them. The animation is illustrative.
const core = [[0,0],[3,0],[3.9,1.5],[2,2.6],[-.4,1.4]];
const add = ([x,y],[a,b],t=1) => [x+t*a,y+t*b];
const sub = (p,q) => add(p,q,-1);
const norm = p => Math.hypot(...p);
const unit = p => p.map(x=>x/norm(p));
const dot = (p,q) => p[0]*q[0]+p[1]*q[1];
const lerp = (a,b,t) => add(a,sub(b,a),t);
const r = .42;
const D = 2*r+Math.max(...core.flatMap(p=>core.map(q=>norm(sub(p,q)))));
// Linear losses with unit gradients. Angles describe the descent directions.
// The first loss is zero. The public anchor is the origin.
const angles = [201,200,172,132,42,-5,-15,-120];
const T = angles.length+1, eta = D/Math.sqrt(T);
function support(v) {
  const c = core.reduce((a,b)=>dot(a,v)>=dot(b,v)?a:b);
  return add(c,v,r);
}
export function trajectory() {
  const states = [];
  let k,z;
  for (let t=2; t<=T; ++t) {
    const b = t===2?0:norm(sub(z,k));
    const v = t===2?[1,0]:unit(sub(z,k));
    const y = support(v), c = add(y,v,-r);
    if (t===2) z=k=c;
    const d = sub(c,k), lambda = b>r?b*(b-r)/(b+2*D)**2:0;
    const K = add(k,d,lambda), Z = add(z,add(d,sub(z,k)),-lambda);
    const E = Math.max(0,norm(sub(Z,K))-r);
    const x = E>0?add(K,unit(sub(Z,K)),r):Z;
    const angle = angles[t-2]*Math.PI/180;
    const g = [-Math.cos(angle),-Math.sin(angle)];
    const next = add(Z,g,-eta);
    states.push({t,k,z,b,v,y,c,d,lambda,K,Z,E,x,g,next});
    k=K; z=next;
  }
  return states;
}

function render({el}) {
  const frames = [];
  function frame(s,kind,lines,caption) { frames.push({...s,kind,lines,caption}); }
  frame({t:1,x:[0,0]},'Anchor','1','Play the public anchor. No oracle call is needed.');
  for (const s of trajectory()) {
    if (s.t===2) {
      frame(s,'Initialize','2','Query to the right. Move one radius inward from y to initialize both k and z.');
    } else {
      frame(s,'Query','5–6','The unit vector v points from k to z. Query −v to find the support point y in direction v.');
      frame(s,'Correct','7–8',`Move k toward c and subtract that displacement from z. Also pull z toward the old k. Here λ = ${s.lambda.toFixed(3)}.`);
    }
    frame(s,'Play','9',s.E>0?`Project z onto the green ball to play x. The distance from z to x is ${s.E.toFixed(2)}. The iterate z stays put.`:'The iterate is already in the ball. Play x = z.');
    frame(s,'Update','10',`Take a gradient step from z. The center k stays fixed.${s.t===T?' This ends the run.':''}`);
  }
  const host = document.createElement('div');
  host.className='rb-motion';
  host.setAttribute('role','group');
  host.setAttribute('aria-label','Algorithm 1 on a rounded polygon');
  host.innerHTML=`
    <div class="rb-head"><strong></strong><span></span></div>
    <svg viewBox="0 0 624 402" role="img"></svg>
    <div class="rb-key"><span style="color:#087565"><i>k</i> center</span><span style="color:#6639ae"><i>z</i> iterate</span><span style="color:#205eb1"><i>y</i> reply</span><span style="color:#b3440b"><i>x</i> play</span></div>
    <div class="rb-readout" aria-live="polite"></div>
    <div class="rb-bar">
      <button type="button" class="rb-run"></button>
      <button type="button" aria-label="Restart from the anchor" title="Restart from the anchor">↺</button>
      <button type="button" aria-label="Previous step" title="Previous step">‹</button>
      <input type="range" min="0" max="${frames.length-1}" step="1" aria-label="Algorithm step">
      <button type="button" aria-label="Next step" title="Next step">›</button>
    </div>`;
  el.append(host);
  const [run,reset,prev,next] = host.querySelectorAll('button');
  const range = host.querySelector('input'), svg = host.querySelector('svg');
  const note = host.querySelector('.rb-readout');
  const header = host.querySelector('strong'), ref = host.querySelector('.rb-head span');
  const teal='#087565', purple='#6639ae', blue='#205eb1', rust='#b3440b', ink='#334965';
  const scale=93, R=r*scale;
  const screen=([x,y])=>[150+x*scale,320-y*scale];
  const polygon=core.map(screen).join(' ');
  // A stroke of width 2r with round joins draws the exact parallel body.
  const base=`<polygon points="${polygon}" fill="#eef3fa" stroke="#7186a1" stroke-width="${2*R+3}" stroke-linejoin="round"/>
    <polygon points="${polygon}" fill="#eef3fa" stroke="#eef3fa" stroke-width="${2*R}" stroke-linejoin="round"/>
    <polygon points="${polygon}" fill="#d7e3f2" stroke="#abbfd6" stroke-width="1.2"/>`;
  function draw(f,u) {
    const {t,kind,v,y,c,x} = f;
    const query=kind==='Query', init=kind==='Initialize', correct=kind==='Correct', play=kind==='Play', update=kind==='Update';
    const k=correct?lerp(f.k,f.K,u):query?f.k:f.K;
    const z=correct?lerp(f.z,f.Z,u):query?f.z:update?lerp(f.Z,f.next,u):f.Z;
    let art=base;
    const marks=[];
    function circle(p,radius,fill,color,width=2,dash='') {
      const [x,y]=screen(p);
      art+=`<circle cx="${x}" cy="${y}" r="${radius}" fill="${fill}" stroke="${color}" stroke-width="${width}" stroke-dasharray="${dash}"/>`;
    }
    function line(p,q,color,w=2,dash='',arrow=false) {
      const a=screen(p), b=screen(q);
      art+=`<path d="M${a}L${b}" stroke="${color}" stroke-width="${w}" stroke-dasharray="${dash}" fill="none"/>`;
      if (arrow && norm(sub(b,a))>11) {
        const d=unit(sub(b,a)), h=add(b,d,-11), n=[-d[1],d[0]];
        art+=`<path d="M${b}L${add(h,n,5)}L${add(h,n,-5)}Z" fill="${color}"/>`;
      }
    }
    function mark(p,name,color) {
      marks.push({p,name,color});
      circle(p,6,color,'#fff',2);
    }
    if (t>1) {
      if (correct || query || init) {
        const n=[-v[1],v[0]];
        art+=`<g opacity="${query||init?u:0.55}">`;
        circle(c,R,'#cfe1ff77',blue,2,'6 4');
        line(add(y,n,-.65),add(y,n,.65),blue,1.6);
        line(c,y,blue,2.4);
        art+='</g>';
        if (!init) {
          line(f.k,c,'#6a859f',1.8,'5 5');
          if(query) line(f.k,add(f.k,v,Math.min(f.b,1.5)*u),blue,3,'',true);
        }
      }
      if (correct) {
        circle(f.k,R,'none','#70a39c',1.5,'4 4');
        circle(f.k,4,'#fff',teal); circle(f.z,4,'#fff',purple);
        line(f.k,k,teal,3,'',true);
        line(f.z,z,purple,3,'',true);
      }
      circle(k,R,'#c1f3e8b0',teal,2.6);
      if(query || correct) line(k,z,ink,1.6,'4 5');
      if(play && f.E>0) line(z,lerp(z,x,u),rust,2.5,'6 5',true);
      if(update) {
        circle(f.Z,4,'white',purple);
        line(f.Z,z,purple,2.8,'',true);
      }
      if ((query || init || correct) && (correct || u>.6)) {
        if(!init) mark(c,'c',blue);
        mark(y,'y',blue);
      }
      if(t===2 && !update) mark(k,init?'k = z':'k = z = x',play?rust:teal);
      else {
        mark(k,t===2?'k = x':'k',teal);
        if(t!==2 || u>.06) mark(z,'z',purple);
        // Intermediate points on the dashed segment need not be feasible.
        if(t!==2 && (update || (play && u===1))) mark(x,'x',rust);
      }
    } else mark(x,'x',rust);
    // Keep labels clear of other points and of the diagram edges.
    const labels=[];
    for(const {p,name,color} of marks) {
      const [a,b]=screen(p), w=name.length*6+5;
      const candidates=[[0,-24],[0,26],[-23,0],[23,0],[19,-19],[-19,19],[19,19],[-19,-19]];
      for (const [dx,dy] of candidates) {
        const X=a+dx, Y=b+dy;
        if (X<w+2 || X>622-w || Y<15 || Y>386) continue;
        if (labels.some(([l,h,m])=>Math.abs(X-l)<m+w && Math.abs(Y-h)<28)) continue;
        if (marks.some(o=>o.p!==p && Math.abs(screen(o.p)[0]-X)<w+6 && Math.abs(screen(o.p)[1]-Y)<18)) continue;
        labels.push([X,Y,w]);
        art+=`<text x="${X}" y="${Y}" text-anchor="middle" dominant-baseline="central" fill="${color}" stroke="white" stroke-width="5" paint-order="stroke" font-family="Georgia,serif" font-size="26" font-style="italic">${name}</text>`;
        break;
      }
    }
    svg.innerHTML=art;
  }
  const ease=t=>t*t*(3-2*t);
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let index=frames.findIndex(f=>f.t===4 && f.kind==='Query');
  let progress=1, running=false, raf, last;
  function show() {
    const f=frames[index];
    header.textContent=`Round ${f.t} of ${T} · ${f.kind}`;
    ref.textContent=`${f.lines.includes('–')?'Lines':'Line'} ${f.lines}`;
    note.textContent=f.caption;
    svg.setAttribute('aria-label',`${header.textContent}. ${f.caption}`);
    range.value=index;
    range.setAttribute('aria-valuetext',header.textContent);
    prev.disabled=index===0; next.disabled=index===frames.length-1;
    run.textContent=running?'Pause':index===frames.length-1?'Replay':'Run';
    draw(f,reduced.matches?1:ease(Math.min(1,progress)));
  }
  function stop() {
    running=false;
    cancelAnimationFrame(raf);
    show();
  }
  function seek(i) {
    index=Math.max(0,Math.min(frames.length-1,i));
    progress=1; stop();
  }
  function tick(now) {
    progress+=Math.min(80,now-last)/1000;
    last=now;
    if (progress>=2.35) {
      if(index===frames.length-1) return stop();
      progress=0; index++; show();
    }
    if (!reduced.matches && progress<=1.1) {
      const u=Math.min(1,progress);
      draw(frames[index],ease(u));
    }
    raf=requestAnimationFrame(tick);
  }
  run.onclick=()=>{
    if (running) return stop();
    if (index===frames.length-1 && progress>=1) {index=0; progress=0;}
    running=true; last=performance.now(); show();
    raf=requestAnimationFrame(tick);
  };
  reset.onclick=()=>seek(0);
  prev.onclick=()=>seek(index-1);
  next.onclick=()=>seek(index+1);
  range.oninput=()=>seek(+range.value);
  const hide=()=>{if(document.hidden && running) stop();};
  document.addEventListener('visibilitychange',hide);
  show();
  return ()=>{cancelAnimationFrame(raf);document.removeEventListener('visibilitychange',hide);host.remove();};
}
export default {render};
