// Same recurrences and independent DP checks as the offline demo.
// Keep this block in sync with demo.html. See tests/check_demo.py.
'use strict';
function solve(p,M){
  const U=p.length-1,R=Math.floor(Math.sqrt(3*U))+1,D=3*R*U;
  const best=Array(2*U+1).fill(0),deg=Array(U+1).fill(0);
  const g=Array.from({length:U+1},()=>[]),edges=[];
  for(let i=1;i<=U;i++) if(Number.isFinite(p[i])){
    for(const j of g[0]){
      const k=best[i+j];
      if(!k||p[i]+p[j]>=p[k]+p[i+j-k])best[i+j]=i;
    }
    g[0].push(i);
  }
  best.forEach((i,s)=>{if(i){deg[i]++;deg[s-i]++}});
  best.forEach((i,s)=>{
    if(!i)return;
    let j=s-i;
    if(deg[i]>deg[j]||deg[i]===deg[j]&&i>j)[i,j]=[j,i];
    g[i].push(j);edges.push([i,j]);
  });
  const f=Array(M+1).fill(-Infinity),head=Array(M+1).fill(0),jump=Array(M+1).fill(0),big=Array(M+1).fill(0);
  const tries=Array.from({length:M+1},()=>[]),distinct=Array(M+1).fill(false);
  f[0]=0;
  for(let s=0;s<=M;s++)if(Number.isFinite(f[s])){
    const i=head[s], y=s-i;
    jump[s]=head[y]===i?jump[y]:y;
    big[s]=s-jump[s]>=R*i?s:big[jump[s]];
    distinct[s]=s<D;
    function add(w,kind){
      const t=s+w,v=f[s]+p[w],j=Math.max(i,w);
      if(t>M)return;
      tries[s].push({w,t,v,j,kind});
      if(v>f[t]||v===f[t]&&j>head[t]){f[t]=v;head[t]=j}
    }
    for(let x=s<D?s:big[s];x;x=s<D?jump[x]:big[jump[x]]){
      const w=head[x];
      if(x-jump[x]>w)distinct[s]=false;
      add(w,s<D?tr('重复','repeat'):tr('高频','frequent'));
    }
    if(distinct[s]) for(const w of g[i]) add(w,s?tr('出边','edge'):tr('单件','item'));
  }
  const plain=[0];
  for(let t=1;t<=M;t++){
    let v=-Infinity,j=0;
    for(const w of g[0])if(t>=w&&Number.isFinite(plain[t-w])){
      const z=plain[t-w]+p[w];
      if(z>=v){v=z;j=w}
    }
    if(f[t]!==v||head[t]!==j)throw Error(tr("容量 ","Capacity ")+t+tr(" 没有通过朴素 DP 检查。"," failed the ordinary DP check."));
    plain.push(v);
  }
  return {p,U,M,R,D,f,head,jump,big,tries,g,edges,deg,distinct};
}
function solveLive(p,M) {
  const U=p.length-1;
  const f=Array(M+1).fill(-Infinity),head=Array(M+1).fill(0),jump=Array(M+1).fill(0);
  const cnt=Array(M+1).fill(0),top=cnt.slice(),lo=cnt.slice(),distinct=Array(M+1).fill(false);
  const g=Array.from({length:U+1},()=>[]),hot=Array(U+1).fill(Infinity),high=[],edges=[];
  const tries=Array.from({length:M+1},()=>[]),before=f.slice(),kept=[],items=[];
  for(let i=1;i<=U;i++)if(Number.isFinite(p[i]))g[0].push(i);
  f[0]=0;
  for(let s=1;s<=M;s++) {
    before[s]=f[s];
    if(s<=U&&p[s]>f[s]){f[s]=p[s];head[s]=s}
    const i=head[s];
    if(!i)continue;
    const y=s-i;
    cnt[s]=head[y]===i?cnt[y]+1:1;
    jump[s]=s-i*cnt[s];
    const q=top[jump[s]];
    top[s]=cnt[s]>=cnt[q]?s:q;
    const m=cnt[top[s]];
    const done=new Set();
    function add(w,kind) {
      const t=s+w,v=f[s]+p[w],j=Math.max(i,w);
      if(t>M||done.has(w))return;
      done.add(w);tries[s].push({w,t,v,j,kind});
      if(v>f[t]||v===f[t]&&j>head[t]){f[t]=v;head[t]=j}
    }
    for(let x=top[s];x&&cnt[x]>=m-1;x=top[jump[x]]) {
      lo[s]=head[x];
      add(head[x],m===1?tr('重复','repeat'):tr('次数','count'));
    }
    if(m>1)continue;
    distinct[s]=true;
    if(i===s) {
      for(const w of items)add(w,tr('配对','pair'));
      items.push(i);
    } else {
      if(s===i+lo[s]) {
        edges.push([i,lo[s],s]);
        for(const w of [i,lo[s]])if(hot[w]>s){
          g[w].push(s-w);
          if(g[w].length**2>=s){hot[w]=s;high.push(w)}
        }
      }
      const u=lo[s];
      for(const w of hot[u]<=s?high:g[u])add(w,hot[u]<=s?tr('标记','marked'):tr('邻居','neighbor'));
    }
  }
  const plain=[0];
  for(let s=1;s<=M;s++) {
    let v=-Infinity,j=0;
    for(const w of kept)if(w<=s&&Number.isFinite(plain[s-w])){
      const z=plain[s-w]+p[w];
      if(z>=v){v=z;j=w}
    }
    if(s<=U&&p[s]>v){kept.push(s);v=p[s];j=s}
    let full=-Infinity;
    for(const w of g[0])if(w<=s)full=Math.max(full,plain[s-w]+p[w]);
    if(v!==full||f[s]!==full||head[s]!==j)throw Error(tr('容量 ','Capacity ')+s+tr(' 没有通过朴素 DP 检查。',' failed the ordinary DP check.'));
    plain.push(v);
  }
  return {p,U,M,f,head,jump,top,cnt,lo,distinct,tries,before,hot,edges,g,kept};
}
function liveExplain(s) {
  const {f,p,head,U,top,cnt,lo,before,hot}=model;
  if(!s)return tr('按重量从小到大读入，空方案只用来初始化。','Read weights in order. The empty packing initializes the table.');
  if(!Number.isFinite(f[s]))return tr('无法恰好拼出这个容量，不产生转移。','No exact packing exists here, so there are no transitions.');
  let text='';
  if(s<=U&&Number.isFinite(p[s])) {
    if(head[s]===s)text=tr('单件价值 ','Single item value ')+p[s]+tr('，',', ')+(Number.isFinite(before[s])?tr('优于先前的 ','beating the previous value of ')+before[s]:tr('更轻的物品无法拼出该重量','no lighter combination fits'))+tr('，保留。','. Keep it. ');
    else text=tr('单件价值 ','Single item value ')+p[s]+tr('，已有方案的价值为 ','. The current best is ')+before[s]+tr('，删掉单件 ','. Drop weight ')+s+tr('。','. ');
  }
  const m=cnt[top[s]];
  if(m>1)return text+tr('最多出现 ','Maximum count ')+m+tr(' 次。只尝试至少出现 ','. Try counts of at least ')+(m-1)+tr(' 次、且次数不低于所有更轻物品的重量。',' that also match or exceed every lighter weight’s count.');
  if(head[s]===s)return text+tr('试着重复一次，并和此前保留的每种重量配对。','Try another copy and pair it with each earlier retained weight.');
  const u=lo[s];
  return text+tr('先尝试已有重量。最轻的 ','Try the existing weights first. The lightest weight ')+u+(hot[u]<=s?tr(' 已标记，再试所有标记点。',' is marked, so try all marked weights. '):tr(' 未标记，再试它的邻居。',' is unmarked, so try its neighbors. '))+tr('同一重量合并显示。','Duplicate attempts appear only once.');
}
