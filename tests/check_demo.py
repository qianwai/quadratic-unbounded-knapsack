"""Run from any directory with Python 3 and Node.js. Uses no third-party packages."""
from pathlib import Path
from hashlib import sha256
import subprocess
import re

root = Path(__file__).resolve().parents[1]
docs = root / 'docs'
solver = (docs / 'solver.js').read_text(encoding='utf-8')
offline = (root / 'demo.html').read_text(encoding='utf-8')
assert solver[solver.index('function solve(p,M)'):].strip() in offline, 'Solver differs from demo.html'
assert sha256((docs / 'paper/paper.pdf').read_bytes()).hexdigest() == 'c61995c1ad3ee1c7e6e1d234c1cf2b914c6f1dfe09a575a3a15fdf637bdfc6ec'
for path in (docs / 'index.html', docs / 'zh/index.html', docs / 'paper/index.html'):
    html = path.read_text(encoding='utf-8')
    for link in re.findall(r'(?:href|src)="([^"]+)"',html):
        if not link.startswith(('https:', '#')):
            target=(path.parent/link.split('#')[0]).resolve()
            assert target.exists(), target
subprocess.run(['node', '--check', docs / 'lab.js'], check=True)
lab = (docs / 'lab.js').read_text(encoding='utf-8')
presets = lab[lab.index('const presets'):lab.index('const icon')]
parser = lab[lab.index('function parse('):lab.index('function stateURL(')]
tests = r"""
const assert = require('node:assert/strict');
for(const bad of ['','x x','x <script>', '1.5','1000000001','1 '.repeat(15)]) {
  assert.throws(()=>parse(bad));
}
let seed=107117;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
const samples=presets.map(([,text])=>parse(text));
samples.push(parse('-1000000000'),parse('1000000000 x x 2'),parse('x x x 0'));
for(let i=0;i<100;i++) {
  const p=[-Infinity, ...Array.from({length:1+rnd(14)},()=>rnd(4)?rnd(15)-7:-Infinity)];
  if(!p.some(Number.isFinite))p[1]=0;
  samples.push(p);
}
for(const p of samples) {
  assert.deepEqual(parse(serialize(p)),p);
  const a=solveLive(p,1000+p.length-1),b=solve(p,1000+p.length-1);
  assert.deepEqual(a.f,b.f);
  for(const m of [a,b]){
    const value=[0];
    for(let s=1;s<=1000;s++){
      const w=m.head[s];
      value[s]=w?value[s-w]+p[w]:-Infinity;
      assert.equal(value[s],m.f[s]);
      for(const t of m.tries[s]){
        assert(t.v<=m.f[t.t]);
        assert.equal(s+t.w,t.t);
      }
    }
  }
}
const demo=solveLive(samples[0],1004);
assert.equal(demo.f[7],11);
assert.deepEqual(demo.kept,[2,3]);
assert.equal(demo.f[1],-Infinity);
console.log(samples.length,'inputs checked for both solvers, capacities 0 through 1000');
"""
subprocess.run(['node'], input=('const tr=(cn,en)=>en;\n'+solver+presets+parser+tests).encode(), check=True)
