"""Run the standalone contest executable with official samples and generated data."""
from pathlib import Path
from heapq import heappush, heappop
from random import Random
from statistics import median
from subprocess import run
from time import perf_counter
import sys

exe = str(Path(sys.argv[1] if len(sys.argv)>1 else "build/ndpc_n.exe").resolve())
repeats = int(sys.argv[2]) if len(sys.argv)>2 else 3
rng = Random(20051)


def test(p, w, ans, name=None):
    data = (f"{len(p)} {len(w)}\n" + " ".join(map(str,p)) + "\n" +
            "\n".join(map(str,w)) + "\n").encode()
    elapsed = []
    for _ in range(repeats if name else 1):
        start = perf_counter()
        proc = run([exe], input=data, capture_output=True, timeout=30, check=True)
        elapsed.append((perf_counter()-start)*1000)
        got = list(map(int, proc.stdout.split()))
        if len(got) != len(ans):
            raise AssertionError((len(got),len(ans)))
        if got != ans:
            i = next(i for i in range(len(got)) if got[i]!=ans[i])
            raise AssertionError((name, p[:10], w[i], got[i], ans[i]))
    if name:
        print(f"{name},n={len(p)},q={len(w)},median_ms={median(elapsed):.2f},times_ms=" +
              "/".join(f"{x:.2f}" for x in elapsed), flush=True)


test([2,1,7,4], list(range(1,10)), [2,4,7,9,11,14,16,18,21])
test([104,231,361,478,661,765,963,1132,1402,1552],
     [1,10,15,27,48,100,853822501,687675302,281611653,844033520],
     [104,1552,2213,4206,7460,15572,133006571782,107124530332,43868837466,131481666104])
for rep in range(40):
    n=rng.randint(1,65)
    p=[rng.randint(0,10**9) if rep%2 else rng.randrange(8) for _ in range(n)]
    if rep%3==0:
        p[-1]=10**9
        p[:-1]=[x//n for x in p[:-1]]
    f=[0]
    for x in range(1,2*n*n+2):
        f.append(max(f[x-i-1]+p[i] for i in range(min(x,n))))
    test(p,list(range(1,len(f))),f[1:])
print("PASS  official_samples=2  random_full_tables=40",flush=True)

n=4000
w=[1,n-1,n,n+1,n*(n-1)-1,n*(n-1),n*(n-1)+1,n*n,10**9-1,10**9]
w += [rng.randint(1,10**9) for _ in range(200000-len(w))]
test([10**9]*n, w, [x*10**9 for x in w], "best_weight_1")
test([200000*i-1 for i in range(1,n+1)], w,
     [200000*x-(x+n-1)//n for x in w], "all_weights_close")

# Subtract the linear price x*base. Only the last two weights have a bonus.
# For k bonus items, take max(0, k*n-x) copies of n-1. Beyond floor(x/n)
# the net gain is bonus - loss*n < 0, so trying q and q+1 is sufficient.
base,bonus,loss=100000,600000000,150001
p=[i*base for i in range(1,n+1)]
p[-1]+=bonus
p[-2]+=bonus-loss
def oracle(x):
    q,r=divmod(x,n)
    extra=bonus-loss*(n-r) if (q+1)*(n-1)<=x else 0
    return x*base+q*bonus+max(extra,0)
test(p,w,[oracle(x) for x in w],"long_transient")

# Taking at most one item for the residue always realizes the triangle
# inequality lower bound on total loss. Nearly all larger answers have ties.
m,r=3991,2731
test([i*200000-(r*i)%m for i in range(1,n+1)],w,
     [x*200000-(r*x)%m for x in w],"modular_ties")

# Independent reference. Price each edge z by z*P[n]-n*P[z] >= 0.
# A path from 0 to x%n of minimum loss and then minimum weight uses
# at most n-1 edges. Add n-items to attain any x above that weight.
def by_residue(prices):
    costs = [z*prices[-1]-n*v for z,v in enumerate(prices,1)]
    assert min(costs)==0
    dist=[(10**30,10**30)]*n
    dist[0]=(0,0)
    heap=[(0,0,0)]
    while heap:
        loss,weight,r=heappop(heap)
        if (loss,weight)!=dist[r]:
            continue
        for z,cost in enumerate(costs,1):
            nr=r+z
            if nr>=n:
                nr-=n
            candidate=(loss+cost,weight+z)
            if candidate<dist[nr]:
                dist[nr]=candidate
                heappush(heap,(*candidate,nr))
    small=[0]
    for x in range(1,n+1):
        small.append(max(small[x-i-1]+prices[i] for i in range(x)))
    def query(x):
        if x<=n:
            return small[x]
        loss,weight=dist[x%n]
        assert x>=weight
        assert (x*prices[-1]-loss)%n==0
        return (x*prices[-1]-loss)//n
    return dist,query

p=[i*200000-rng.randint(1,100000) for i in range(1,n)]+[n*200000]
dist,query=by_residue(p)
large=list(range(1,n+1))
large.extend(y for _,y in dist if y>0)
large.extend(y+n*rng.randint(1,3000) for _,y in dist)
large.extend(rng.randint(n*n,10**9) for _ in range(200000-len(large)))
rng.shuffle(large)
test(p,large,[query(x) for x in large],"dense_noise")

# For q=ceil(x/n)>=100, distribute the deficit d=q*n-x as evenly as
# possible among q items. Its squared loss is < 200000, so no item whose
# cost was clipped at 200000*i can help. For >q items, remove one and
# spread its weight among the others to decrease the unclipped loss.
def convex(x):
    q=(x+n-1)//n
    z,r=divmod(q*n-x,q)
    loss=q*z*z+r*(2*z+1)
    assert loss<200000
    return 200000*x-loss

p=[max(0,200000*i-(n-i)**2) for i in range(1,n+1)]
hard=[100*n-n+1,100*n,100*n+1,n*(n-1)-1,n*(n-1),n*(n-1)+1,10**9]
hard.extend(rng.randint(100*n,n*n) for _ in range(180000))
hard.extend(rng.randint(n*n,10**9) for _ in range(200000-len(hard)))
test(p,hard,[convex(x) for x in hard],"quadratic_loss")

# Many different light types alongside a single high-multiplicity type.
# With q items and total deficit d>=q, pay 40*d-20*q plus one per
# nonzero power of two used to write d-q. All popcounts are at most 12.
# Replacing an allowed item by the n-item costs >=20 more in the first
# two terms. Extra items add a deficit n. A zero-price item loses >=190000.
p=[0]*n
p[-1]=190000*n
for d in [1]+[1+(1<<j) for j in range(12)]:
    p[n-d-1]=190000*(n-d)-(40*d-20+int(d>1))
def binary(x):
    q=(x+n-1)//n
    d=q*n-x
    assert q>=12
    if d<q:
        return 190000*x-20*d
    return 190000*x-(40*d-20*q+bin(d-q).count("1"))

mixed=[]
for _ in range(180000):
    q=rng.randint(12,n-1)
    mixed.append(q*n-rng.randint(q,n-1))
mixed.extend(rng.randint(12*n,10**9) for _ in range(200000-len(mixed)))
test(p,mixed,[binary(x) for x in mixed],"binary_deficits")
print("PASS  max_size_answers=1400000 per repetition  seed=20051",flush=True)
