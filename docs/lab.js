'use strict';
const $ = id => document.getElementById(id);
const zh = document.documentElement.lang === 'zh-CN';
const tr = (cn,en) => zh ? cn : en;
const presets = [
  [tr('可替代的物品','Replaceable item'), 'x 3 5 6', 7],
  [tr('不可达的容量','Unreachable weight'), 'x x x 5 x 8 x x x 12', 17],
  [tr('最少硬币数','Fewest coins'), '-1 -1 x -1 x x x -1', 6],
  [tr('标记顶点','Marked vertices'), '-1 -1 x -1 x x -1', 9],
  [tr('高频重量','Frequent weights'), 'x x x x x x x x x x -1 -1', 269]
];
const icon = paths => '<svg height="18" width="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="'+paths+'"/></svg>';
const linkIcon = icon('M10 13a5 5 0 0 0 7.5.5l3-3a5 5 0 0 0-7-7l-1.7 1.7M14 11a5 5 0 0 0-7.5-.5l-3 3a5 5 0 0 0 7 7l1.7-1.7');
const arrow = dir => icon(dir>0?'m9 6 6 6-6 6':'m15 6-6 6 6 6');
const label = (cn,en) => 'aria-label="'+tr(cn,en)+'" title="'+tr(cn,en)+'"';
const playIcon = icon('M7 4l13 8-13 8Z');
const cp = tr('容量','Capacity'), va = tr('价值','Value'), wt = tr('重量','Weight');
const signs = n => n > 0 ? '+'+n : String(n);
const shown = n => Number.isFinite(n) ? n : '—';
const limit = 1000;
let model, cap, live=true, timer, clearShare;
$('lab').innerHTML = `
  <div class="tools">
    <div class="toggle" role="group" aria-label="${tr('算法','Algorithm')}">
      <button id="online">${tr('在线版 · 41 行','Online · 41 lines')}</button>
      <button id="static">${tr('静态版 · 39 行','Static · 39 lines')}</button>
    </div>
    <div class="actions">
      <button id="reset" ${label('重置示例','Reset example')}>${icon('M3 4v6h6M3 10a9 9 0 1 1 2 8')}<span>${tr('重置','Reset')}</span></button>
      <button id="share" ${label('复制当前示例链接','Copy a link to this example')}>${linkIcon}<span>${tr('分享','Share')}</span></button>
    </div>
  </div>
  <div class="board">
    <section class="inputs">
      <div class="between"><h2>${tr('物品','Items')}</h2><button id="edit">${icon('M14 5l5 5m-16 11 5-1L21 7a2 2 0 0 0 0-3l-1-1a2 2 0 0 0-3 0L4 16Z')}${tr('编辑','Edit')}</button></div>
      <select id="preset" ${label('选择示例','Choose a preset')}>
        ${presets.map(([s],i)=>'<option value="'+i+'">'+s+'</option>').join('')}
        <option disabled value="custom">${tr('自定义','Custom items')}</option>
      </select>
      <div class="item titles"><span>${wt}</span><span>${va}</span><span>${tr('已用','Used')}</span></div>
      <div id="items"></div>
      <div id="reason"></div>
    </section>
    <section class="output">
      <div class="between">
        <div class="capacity"><label for="cap">${cp}</label>
          <div class="step"><button id="prev" ${label('上一格','Previous capacity')}>${arrow(-1)}</button>
          <input id="cap" type="number" min="0" max="1000" value="7">
          <button id="next" ${label('下一格','Next capacity')}>${arrow(1)}</button></div>
          <button id="play">${playIcon}</button>
        </div>
        <div class="score">${tr('最优价值','Best value')}<b id="answer" aria-live="polite"></b></div>
      </div>
      <div class="pack"><div id="bag"></div><div id="ruler"></div></div>
      <div class="math" id="sum"></div>
      <div class="between plot-head"><h3>${tr('各容量的最优价值','Best value by capacity')}</h3><span id="window"></span></div>
      <div id="plot"></div>
      <div class="plot-note">${tr('点选任意列可切换容量，虚线表示不可达。','Select a column to change capacity. Dashes mark unreachable weights.')}</div>
    </section>
  </div>
  <div class="check" id="check" role="status"></div>
  <section class="moves">
    <div class="between"><h2>${tr('下一步尝试哪些重量？','Which weights can we try next?')}</h2><span id="num"></span></div>
    <div class="explanation"><div><p id="description"></p><div id="choices"></div></div>
      <div class="network"><svg viewBox="0 0 320 156" id="graph" role="img"></svg>
      <small id="legend"></small></div>
    </div>
  </section>
  <dialog id="editor">
    <form id="form">
      <h2>${tr('编辑物品','Edit items')}</h2>
      <label for="prices">${tr('从重量 1 开始依次输入价值，缺项填 x。','Enter values in order, starting at weight 1. Use x for a missing weight.')}</label>
      <input id="prices" maxlength="210" autocomplete="off" spellcheck="false">
      <p>${tr('最多 14 个位置，价值为 −10⁹ 到 10⁹ 的整数。例：x 3 5 6','Up to 14 positions. Use integers from −10⁹ to 10⁹. Example: x 3 5 6')}</p>
      <div id="error" role="alert"></div>
      <div class="actions"><button type="button" id="cancel">${tr('取消','Cancel')}</button>
        <button class="cta">${tr('应用','Apply')}</button></div>
    </form>
  </dialog>`;

function parse(text) {
  const parts=text.trim().split(/[\s,，]+/);
  if(parts.length>14) throw Error(tr('最多 14 个位置。','Use at most 14 positions.'));
  const p=[-Infinity];
  for(const s of parts){
    if(/^(x|-|—)$/i.test(s))p.push(-Infinity);
    else if(/^[+-]?\d+$/.test(s)&&Math.abs(Number(s))<=1e9)p.push(Number(s));
    else throw Error(tr('请检查整数、范围和缺项标记 x。','Use x or an integer from −10⁹ to 10⁹.'));
  }
  if(!p.some(Number.isFinite))throw Error(tr('至少需要一种物品。','Include at least one item.'));
  return p;
}
const serialize=p=>p.slice(1).map(n=>Number.isFinite(n)?n:'x').join(' ');
function stateURL(target) {
  const url = new URL(target,location.href);
  url.search = new URLSearchParams({p:serialize(model.p),s:cap,mode:live?'online':'static'});
  return url.href;
}
function load(p,s,online=live) {
  stop();
  const result=(online?solveLive:solve)(p,limit+p.length-1);
  live=online; model=result;
  $('online').setAttribute('aria-pressed',live);
  $('static').setAttribute('aria-pressed',!live);
  const preset=presets.findIndex(a=>a[1]===serialize(p));
  $('preset').value=preset<0?'custom':String(preset);
  $('check').innerHTML=icon('M5 12l4 4L19 6')+tr('已逐格核对容量 0 至 1000 的普通 DP 答案','Checked against ordinary DP for capacities 0–1,000');
  select(s);
}
function loadPreset(k) {
  const [,text,s]=presets[k];
  load(parse(text),s);
}
const colors=['#2e56d4','#008475','#b75410','#8655c0','#b13b63','#426579','#6b7920'];
const color=w=>colors[model.g[0].indexOf(w)%colors.length];
function items(counts) {
  $('items').innerHTML=model.g[0].map(w=>`<div class="item" style="--c:${color(w)}">
    <b><i></i>${w}</b>
    <div class="edit-val"><button data-id="${w}" data-delta="-1" ${label('降低重量 '+w+' 的价值','Decrease value for weight '+w)} ${model.p[w]===-1e9?'disabled':''}>−</button>
    <span class="${String(model.p[w]).length>6?'wide':''}">${model.p[w]}</span>
    <button data-id="${w}" data-delta="1" ${label('提高重量 '+w+' 的价值','Increase value for weight '+w)} ${model.p[w]===1e9?'disabled':''}>+</button></div>
    <span>${counts[w]||0}</span></div>`).join('');
  const dropped=live?model.g[0].filter(w=>w<=cap&&!model.kept.includes(w)):[];
  $('reason').textContent=dropped.length?tr('已略过可替代的重量 '+dropped.join('、')+'。','Dropped replaceable '+(dropped.length===1?'weight ':'weights ')+dropped.join(', ')+'.'):
    tr('调整价值，观察最优组合的变化。','Adjust a value to see when the packing changes.');
}
function packing() {
  const {head,p,f}=model, counts=[], group=[], path=new Set();
  for(let x=cap;head[x];x-=head[x]){
    const w=head[x];
    if(!counts[w])group.push(w);
    counts[w]=(counts[w]||0)+1;
    path.add(x-w);
  }
  items(counts);
  const reachable=Number.isFinite(f[cap]);
  $('answer').textContent=shown(f[cap]);
  $('answer').classList.toggle('long',String(f[cap]).length>6);
  let explanation='';
  if(!reachable)explanation=tr('无法恰好装满','No exact fill');
  else if(!cap)explanation=tr('空方案','Empty packing');
  const pieces=[];
  const merged=group.reduce((n,w)=>n+counts[w],0)>6;
  for(const w of group) {
    if(merged)pieces.push([w,counts[w]]);
    else for(let j=0;j<counts[w];j++)pieces.push([w,1]);
  }
  $('bag').innerHTML=explanation?'<div class="empty">'+explanation+'</div>':pieces.map(([w,n])=>{
    const desc=wt+' '+w+' × '+n+' · '+va+' '+n*p[w];
    return `<div style="flex:${w*n};--c:${color(w)}" class="piece" title="${desc}" aria-label="${desc}">
      <b>${w}${n>1?' × '+n:''}</b><span>${tr('价值 ','Value ')}${signs(p[w]*n)}</span></div>`;
  }).join('');
  const stops=cap<=16?Array.from({length:cap+1},(_,i)=>i):[0,cap];
  $('ruler').innerHTML=stops.map(n=>'<span style="left:'+n*100/(cap||1)+'%">'+n+'</span>').join('');
  const term=(w,n)=> (n>1?n+' × ':'')+(p[w]<0?'('+p[w]+')':p[w]);
  $('sum').textContent=explanation?tr('容量 ','Capacity ')+cap+' · '+explanation:
    pieces.map(([w,n])=>term(w,n)).join(' + ')+' = '+f[cap];
  return path;
}
function plot(path) {
  const {f}=model;
  const count=Math.min(19,Math.max(5,Math.floor($('plot').clientWidth/40)));
  const start=Math.min(Math.max(0,cap-Math.floor(count/2)),limit+1-count);
  const segment=f.slice(start,start+count);
  const finite=segment.filter(Number.isFinite);
  const max=Math.max(...finite,0),min=Math.min(...finite,0),span=max-min||1;
  $('window').textContent=cp+' '+start+'–'+(start+count-1);
  $('plot').innerHTML=segment.map((v,j)=>{
    const s=start+j,ok=Number.isFinite(v);
    const desc=cp+' '+s+' · '+va+' '+shown(v);
    const big=String(v).length>4;
    const display=ok&&big?'≈'+v.toExponential(0).replace('e+','e'):shown(v);
    return `<button data-s="${s}" aria-label="${desc}" title="${desc}" aria-pressed="${cap===s}"
      class="${path.has(s)?'path ':''}${ok?'':'missing'}">
      <span class="cell-val ${big?'big':''}">${display}</span>
      <span class="bar"><i style="bottom:${ok?100*(Math.min(0,v)-min)/span:0}%;height:${ok?Math.abs(v)/span*100:0}%"></i></span>
      <span>${s}</span></button>`;
  }).join('');
}
function graph() {
  const {g,kept,edges,tries,hot}=model;
  const nodes=live?kept.filter(w=>w<=cap):g[0];
  const pairs=live?edges.filter(e=>e[2]<=cap):edges;
  const tried=new Set(tries[cap].map(t=>t.w));
  const pos={};
  nodes.forEach((w,j)=>{
    const a=j*2*Math.PI/nodes.length;
    pos[w]=nodes.length===1?[160,78]:[160-125*Math.cos(a),78+55*Math.sin(a)];
  });
  let svg=pairs.map(([w,u])=>`<line x1="${pos[w][0]}" y1="${pos[w][1]}" x2="${pos[u][0]}" y2="${pos[u][1]}" stroke="#adb8ce" stroke-width="2"/>`).join('');
  for(const w of nodes){
    const [x,y]=pos[w],r=nodes.length<9?18:13;
    svg+=`<g transform="translate(${x} ${y})"><title>${wt} ${w} · ${va} ${model.p[w]}</title>
      <circle r="${r}" fill="${tried.has(w)?color(w):'#fff'}" stroke="${color(w)}" stroke-width="2"/>
      <text text-anchor="middle" y="5" font-size="14" font-weight="650" fill="${tried.has(w)?'#fff':color(w)}">${w}</text>
      ${live&&hot[w]<=cap?'<circle cx="'+(.8*r)+'" cy="'+(-.8*r)+'" r="4" fill="#ffae38" stroke="#fff"/>':''}</g>`;
  }
  if(!nodes.length)svg='<text x="160" y="80" text-anchor="middle" fill="#5a6782">'+tr('暂无保留的重量','No retained weights yet')+'</text>';
  $('graph').innerHTML=svg;
  const name=tr('重量对图','Pair graph')+' · '+pairs.length+tr(' 条边',pairs.length===1?' edge':' edges');
  $('graph').setAttribute('aria-label',name);
  $('legend').textContent=name+tr(' · 实心为候选',' · Filled nodes are candidates')+
    (live&&nodes.some(w=>hot[w]<=cap)?tr(' · 黄点为标记',' · Gold dots mark vertices'):'');
}
function transitions() {
  const {distinct,D,R,tries,f,head}=model;
  const s=cap, trials=tries[s],total=model.g[0].length;
  $('num').textContent=tr('尝试 ','Trying ')+trials.length+' / '+total+tr(' 种重量',' weights');
  $('description').textContent=live?liveExplain(s):
    !Number.isFinite(f[s])?tr('此容量不可达。','No packing reaches this capacity.'):
    !s?tr('从空方案开始，尝试所有物品。','Start with the empty packing and try every item.'):
    s>=D?tr('只尝试出现至少 '+R+' 次的重量。','Only try weights used at least '+R+' times.'):
    distinct[s]?tr('尝试已有的重量，再沿静态图中从 '+head[s]+' 出发的有向边扩展。','Try the weights already used, then follow outgoing edges from weight '+head[s]+' in the static graph.'):
    tr('已有重复重量，只尝试方案中出现过的重量。','A weight repeats. Try each weight in this packing once.');
  $('choices').innerHTML=trials.map(({t,v,w,kind})=>
    `<button data-s="${t}" ${t>limit?'disabled':''} style="--c:${color(w)}">
      <b>+${w} → ${t}</b> <span>${kind} · ${va} ${v}${v===f[t]?' ✓':tr('，最优 ', ' / best ')+f[t]}</span></button>`).join('')+
    (trials.length?'<small>'+tr('✓ 表示候选已达最优。可跳转至容量 1000 以内的状态。','A check marks an optimal move. Jump to any shown capacity up to 1,000.')+'</small>':'');
  graph();
}
function select(s) {
  cap=Math.max(0,Math.min(limit,Math.trunc(Number(s)||0)));
  $('cap').value=cap;
  $('prev').disabled=!cap;
  $('next').disabled=cap>=limit;
  $('lang').href=stateURL($('lang').href);
  plot(packing());
  transitions();
}
function stop(){
  clearInterval(timer);timer=null;
  $('play').innerHTML=playIcon;
  $('play').setAttribute('aria-label',tr('播放','Play'));
  $('play').title=tr('播放','Play');
}
$('play').onclick=()=>{
  if(timer){stop();return}
  if(cap===limit)select(0);
  $('play').innerHTML=icon('M8 5v14M16 5v14');
  $('play').setAttribute('aria-label',tr('暂停','Pause'));
  $('play').title=tr('暂停','Pause');
  timer=setInterval(()=>{select(cap+1);if(cap===limit)stop()},1050);
};
$('cap').onfocus=stop;
$('cap').onchange=e=>select(e.target.value);
$('cap').onkeydown=e=>{if(e.key==='Enter')e.target.blur()};
$('prev').onclick=()=>{stop();select(cap-1)};
$('next').onclick=()=>{stop();select(cap+1)};
$('preset').onchange=e=>loadPreset(Number(e.target.value));
$('online').onclick=()=>load(model.p,cap,true);
$('static').onclick=()=>load(model.p,cap,false);
$('reset').onclick=()=>{live=true;loadPreset(0)};
$('items').onclick=e=>{
  const button=e.target.closest('button');
  if(!button)return;
  const p=model.p.slice(),{id,delta}=button.dataset;
  p[id]+=Number(delta);
  load(p,cap);
  $('items').querySelector('[data-id="'+id+'"][data-delta="'+delta+'"]').focus({preventScroll:true});
};
for(const id of ['plot','choices'])$(id).onclick=e=>{
  const b=e.target.closest('button');
  if(b){stop();select(b.dataset.s);$('plot').querySelector('[aria-pressed=true]').focus({preventScroll:true})}
};
$('edit').onclick=()=>{
  stop();$('error').textContent='';$('prices').value=serialize(model.p);
  $('editor').showModal();$('prices').select();
};
$('cancel').onclick=()=>$('editor').close();
$('form').onsubmit=e=>{
  e.preventDefault();
  try{load(parse($('prices').value),cap);$('editor').close()}
  catch(err){$('error').textContent=err.message}
};
$('share').onclick=async()=>{
  stop();
  const url=stateURL(location.href);
  const node=$('share').querySelector('span');
  try{
    await navigator.clipboard.writeText(url);
    node.textContent=tr('已复制','Copied');
    clearTimeout(clearShare);
    clearShare=setTimeout(()=>node.textContent=tr('分享','Share'),2000);
  }catch{window.prompt(tr('复制此链接','Copy this link'),url)}
};
const query=new URLSearchParams(location.search);
let initial;
try{initial=parse(query.get('p')??presets[0][1])}
catch{initial=parse(presets[0][1])}
load(initial,query.get('s')??7,query.get('mode')!=='static');
window.addEventListener('resize',()=>plot(packing()));
document.addEventListener('visibilitychange',()=>{if(document.hidden)stop()});
