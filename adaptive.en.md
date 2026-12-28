# Building the pair graph during DP

**English** · [简体中文](adaptive.md) · [Home](README.md)

[Solver](adaptive.hpp) · [Example](example.cpp) · [Measurements](experiments.en.md#everyday-inputs)

The [static solver](static.en.md) examines every pair before filling the table. The online solver first asks whether lighter items can replace an item of weight $s$. It reads that item's value only when the DP reaches $s$. It also waits to add an edge until a pair actually wins a DP state.

Let $n$ count input items, $U$ bound their weights, and $T$ be the last capacity. After merging equal weights, let $h$ count the retained weights, $V$ be their maximum (1 if empty), $P$ count retained pairs $i<j$ with $i+j\le T$, and $E$ count states whose chosen solution is exactly two distinct items. Then $E\le\min(P,2V)$.

| Solver | Deterministic time |
|---|---|
| [Pairs](adaptive.hpp) | $O(n+T+P+V^{3/2}\log(V+1))$ |
| [Triples](adaptive3.en.md) | $O(n+T+P+E^{3/2}+V^{4/3}\log(V+1))$ |

Both use $O(U+T)$ space and take $O(n+U^2+T)$ time in the worst case. If copies of weight 1 can replace all other items, $h=V=1$ and the pair solver runs in linear time.

## Input

Use GNU C++17. Ignore index 0, and use `NONE` for missing weights. The templates assume $0\le T\le10^9$ and every feasible total value strictly between $-2^{61}$ and $2^{61}$. The table must fit in memory.

```cpp
#include "adaptive.hpp"

std::vector<long long> p(U+1, adaptiveknap::NONE);
for (auto [w,v] : items) p[w] = std::max(p[w], (long long)v);
auto f = adaptiveknap::solve(p,T);
if (f[T].first != adaptiveknap::NONE) {
    for (int s=T; s; s-=f[s].second) {
        int w = f[s].second;  // take one copy of w
    }
}
```

For the triple solver, use `adaptive3.hpp` and namespace `adaptive3`. Both implementations accept a table for convenience. A streaming implementation can read weights in increasing order at the start of each iteration, keeping earlier values.

If unused capacity is allowed, take prefix maxima or add a zero-value filler of weight 1. Ignore filler copies during reconstruction.

## Which items survive?

Retain a single item of weight $w$ precisely when its value **strictly exceeds** the best exact fill of $w$ using lighter items. An unreachable fill has value $-\infty$. Replacing discarded items recursively always terminates because weights decrease. This preserves every optimal value.

Among solutions using retained items, maximize value and then maximize the vector of counts in decreasing weight order lexicographically. Call the result $X_t$. Every submultiset is the chosen solution at its own weight, since a better replacement would improve $X_t$. Consequently distinct submultisets have distinct sums.

Store only the optimal value and largest weight $i$ at $s$. Adding $w$ gives the update

```cpp
f[s+w] = max(f[s+w], pair{f[s].first+p[w], max(i,w)});
```

Once some transition generates $X_t$, the winning pair contains its value and largest weight $i$. Reconstruction takes $i$ and continues with $X_{t-i}$. The remaining counts need never enter the comparison.

Induct on increasing capacity. If the single item should survive, every candidate from lighter items loses strictly. Otherwise, when the item exists, $X_s$ has at least two items. The following two arguments show that an earlier state generates it before the test `p[s]>f[s].first`. Unreachable states receive no candidate and have no single item. Thus the test implements the definition, including removal on equality. The [static solver](lex.hpp) may reconstruct a different optimum on ties.

## Repeated weights

List the positive counts in $X_s$ from heaviest to lightest. Let $m$ be the largest count. Try adding one more copy of a weight only if its count is at least $m-1$ and at least every count to its right. For $[2,5,1,4,3]$ this selects the weights with counts 5 and 4.

Suppose $X_t$ has maximum count $C\ge2$. Remove one copy of the **lightest** weight $w$ attaining $C$. Its predecessor still contains $C-1$ copies. No count exceeds $C$, and no lighter weight has more than $C-1$ copies. Thus the predecessor tries $w$.

`cnt[s]` counts copies of the heaviest weight $i$. Subtract $i$ times that count to skip the entire run. `top[s]` points to the run with the largest count, preferring the heavier weight on ties. Visit this run, skip it, and follow `top` in the remaining suffix. This visits exactly the suffix maxima, in nonincreasing order of count. Stop below $m-1$. If $m=1$ the loop visits every weight and leaves the lightest in `lo`.

## Distinct weights and delayed edges

At a surviving singleton $i$, try each earlier retained weight $j$ until $i+j>T$. This generates every distinct pair in $O(P+h)$ time. Insert an edge only when the chosen solution at $s$ is a pair of distinct weights.

* Append each endpoint to the other endpoint's list if the list owner is unmarked. When its degree $d$ reaches $d^2\ge s$, mark the owner permanently, append it to `high` and freeze its list.
* At a distinct state with at least two items, let $u$ be the lightest weight. Scan `g[u]` if unmarked, or `high` if marked.

Why is the needed edge available in time? Let $a<b<c$ be the three lightest weights of a distinct target $X_t$. Consider $s_1=t-a$ and $s_2=t-b$. Since $a+b<a+c\le s_2<s_1$, the chosen pair at $a+b$ was processed before either predecessor.

1. If $b$ is unmarked at $s_1$, its list includes $a$.
2. If both are marked at $s_1$, the scan of `high` includes $a$.
3. If only $b$ is marked at $s_1$, then $a$ was also unmarked at the earlier $s_2$. Here $a$ is lightest and its list includes $b$.

At least one predecessor generates the target. Together with the repeated case this completes the induction.

## Counting the work

For counts $c_i$ in any chosen submultiset, distinct sums imply

$$
\prod_i(c_i+1)\le 1+\sum_i i c_i.
$$

A state of weight $s$ with $r$ distinct weights satisfies $2^r\le s+1$. If all items are distinct, $s\le Vr$, so $r=O(\log(V+1))$ and $s=O(V\log(V+1))$.

**Graph scans.** Edges appear only up to $2V$. In a dyadic interval $q\le s<2q$, each newly marked vertex has received at least $\sqrt q$ entries. Fewer than $4q$ entries have arrived in total by the end of the interval. Summing $O(\sqrt q)$ over powers of two gives $O(\sqrt V)$ marked vertices. An unmarked vertex has $d^2<2V$ after its last insertion. Scans therefore cost $O(V^{3/2}\log(V+1))$ in total.

**Repeated weights.** For fixed integer $b\ge3$, set $R=\lfloor(bV)^{1/(b-1)}\rfloor+1$. We cannot choose $bR$ items with at most $R$ copies of each weight. Concentrating counts into $b$ groups of $R$ minimizes the product above, yet $(R+1)^b>bRV+1$. Thus at most $b-1$ weights appear at least $R$ times. Applying the same argument with $R+1$ shows that for $s\ge b(R+1)V$ the maximum count is at least $R+2$. The loop then tries at most $b-1$ weights. Earlier states cost $O(\log(V+1))$ each. Taking $b=3$ gives $O(T+V^{3/2}\log(V+1))$.

The implementation needs neither $V$ nor $R$ in advance.

## Large queries

[ndpc_adaptive.cpp](ndpc_adaptive.cpp) first computes through $N$. The last index with `f[i].second==i` is $V$. Choose the lightest best-density item $b$. By [periodicity](static.en.md#queries), computing through $\max(N,(b-1)V)$ suffices. Preprocessing takes $O(N+bV+P+V^{3/2}\log(V+1))$ and each query takes $O(1)$.

The program skips outgoing transitions when an optimum containing $b$ exists. A state with no such optimum cannot have a chosen subsolution with one, so every needed predecessor still propagates. At $s=b$, the lightest best-density item cannot tie a decomposition into lighter items. At other skipped states the recorded weight is smaller than the capacity, preserving the test for $V$. This implementation keeps the full predecessor table and uses more memory than [the rolling implementation](ndpc_n.cpp).
