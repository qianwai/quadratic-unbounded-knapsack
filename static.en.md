# A static graph of optimal pairs

**English** · [简体中文](static.md) · [Home](README.md)

[39-line solver](lex.hpp) · [Rolling implementation](knapsack.hpp) · [Online alternative](adaptive.en.md)

For $n$ items with positive integer weights at most $U$, compute the best value for every exact weight $0$ through $T$. Each item has unlimited copies. Merge equal weights by maximum value and let $k$ count distinct weights. The short solver uses $O(U+T)$ space and deterministic time

$$
O(n+k^2+U^{3/2}\log(U+1)+T)=O(n+U^2+T).
$$

It uses no convolution. The [triple extension](triples.en.md) removes the logarithm from the $U^{3/2}$ term. The [online solver](adaptive.en.md) also discards items that lighter items can replace.

## One integer breaks ties

Maximize value, then lexicographically maximize the counts $(c_U,\ldots,c_1)$. Let $X_t$ be this unique solution at reachable weight $t$. Any submultiset must be the chosen solution at its own weight, since replacing it by a better solution improves the original. Two consequences follow.

1. Removing one copy of the largest weight $i$ leaves $X_{t-i}$.
2. Distinct submultisets have distinct weight sums. Copies of the same item are indistinguishable.

Store the value $v$ and largest weight $i$ at $s$, using 0 for the empty solution. Adding $w$ gives

```cpp
f[s+w] = max(f[s+w], pair{v+p[w], max(i,w)});
```

For weights 1 through 4 with values 0, 2, 3, 4, both $4+2$ and $3+3$ are optimal at 6. Adding 2 to 4 must record **4**. Provided some transition generates $X_t$, the best pair records exactly its value and largest weight. Even if another candidate ties on both fields, reconstruction takes $i$ and proceeds with $X_{t-i}$. Induction recovers the full chosen solution.

## One pair per sum

For each sum $s=i+j$ of available weights $i>j$, keep the pair maximizing $(p_i+p_j,i)$ and connect its endpoints. There are fewer than $2U$ edges. Any two distinct weights in $X_t$ are adjacent by the submultiset property.

Orient edges from smaller to larger $(d_i,i)$ where $d_i$ is the undirected degree. A vertex of degree $d>0$ has outdegree at most

$$
\min(d,4U/d)\le 2\sqrt U
$$

because all its outgoing neighbors have degree at least $d$ and the degree sum is at most $4U$.

For a target using each weight at most once, generate a singleton from 0. Otherwise remove the weight $w$ of highest graph rank. Every remaining vertex points to $w$. In particular, scanning the outgoing edges of the predecessor's largest weight generates the target. Graph rank and the tie-breaking order may differ.

## Two frequent weights suffice

Set $R=\lfloor\sqrt{3U}\rfloor+1$ and $D=3RU$. Call a weight frequent if it occurs at least $R$ times. For counts $b_i$ in any submultiset of $X_t$,

$$
\prod_i(b_i+1)\le 1+\sum_i i b_i
$$

by distinctness of sums. If we could select $3R$ items with at most $R$ copies per weight, the right side would be at most $3RU+1$, while the left side would be at least $(R+1)^3>3RU+1$. To minimize the product, move one copy from a smaller positive count to a larger count below the cap until only $R,R,R$ remain.

Thus at most two weights are frequent. Any solution of at least $3R$ items has some count at least $R+1$. When $t>D$, remove one copy of such a weight. It remains frequent in the predecessor.

## Transitions and cost

Process reachable capacities in increasing order.

| State | Weights to try |
|---|---|
| $s=0$ | Every available weight |
| $0<s<D$ | Every weight present in $X_s$ |
| $0<s<D$ with all items distinct | Also try the outgoing neighbors of the largest weight |
| $s\ge D$ | Only frequent weights in $X_s$ |

A repeated target at $t\le D$ can lose one copy of any repeated weight and still contain it. For $t>D$ the frequent-weight argument works on either side of the cutoff. The graph covers all distinct targets. This proves the generation condition used for tie-breaking.

With $r$ distinct weights, $2^r\le s+1$. Below $D$, scanning present weights costs $O(U^{3/2}\log(U+1))$ in total. Distinct states also satisfy $s\le rU$, so only $O(U\log(U+1))$ states scan outgoing edges. Each such scan costs $O(\sqrt U)$. Above the cutoff there are at most two attempts per state. Add $O(k^2)$ pair comparisons, linear initialization and the $O(T)$ output cost.

## Jump pointers

Use [the same input format](adaptive.en.md#input) with `lex.hpp` and `lexknap::solve(p,T)`. For largest weight $i$, let $y=s-i$.

* `jump[s]` skips the entire run of $i$. Inherit `jump[y]` if the largest weight at $y$ is still $i$, otherwise use $y$.
* When `s-jump[s]` is at least $Ri$, set `big[s]=s`. Otherwise inherit `big[jump[s]]`. Zero means there is no frequent run.

Follow `jump` for small capacities and `big[jump[x]]` for large ones. Both pointers start at 0 and `g[0]` holds every singleton. The short solver typically uses 24 bytes per capacity.

## Queries

[knapsack.hpp](knapsack.hpp) returns the value table via `knap::solve(p,T)`. Pass a pointer to a `std::vector<int>` as the third argument for reconstruction. Set the fourth argument to `false` to preserve the lexicographic tie rule.

Only the largest weight's count must be incremented when extending a predecessor by that weight. Register it in one of two frequent slots when its count reaches $R$. Keep the distinct weights at small capacities. At large capacities, inherit just the frequent slots and track the largest weight's count. Since transitions span at most $U$, a window covering $U$ positions on either side suffices. Space is $O(T+U\log(U+1))$, including $8(T+1)$ bytes for values.

**Pruning.** Choose a maximum value-to-weight ratio item $b$. Compare incoming candidates with $f[s-b]+p_b$ whenever applicable. If this term wins or ties, record it and skip outgoing transitions. Any optimum containing that subsolution can also contain $b$. Hence a state with no optimum using $b$ still receives every necessary transition. Treat unreachable values as $-\infty$. If the recurrence holds for $U$ consecutive capacities, the ordinary DP recurrence extends it indefinitely.

**Periodicity.** Let $B=(b-1)U$. A feasible packing of weight $t>B$ contains at least $b$ items. Among the $b+1$ prefix sums of any $b$ items, including zero, two agree modulo $b$. Replace the intervening positive multiple of $b$ by copies of $b$ without decreasing value. Thus $f[t]=f[t-b]+p_b$.

For $W>B$, take $q=\lceil(W-B)/b\rceil$ and return $f[W-qb]+qp_b$, preserving unreachability. For $b=1$, only $f[0]$ is needed.

[AtCoder Next DP Contest N](https://atcoder.jp/contests/ndpc/tasks/ndpc2026_n) has every weight from 1 to $N$ and nonnegative values. The [standard program](ndpc_n.cpp) preprocesses in $O(N^2)$ and answers in $O(1)$ per query. The [offline program](ndpc_lowmem.cpp) buckets reduced queries by $\lfloor W/N\rfloor$ so the answers remain in the rolling window. If periodicity starts early, it reduces outstanding queries into the last $b$ positions. Space is $O(N\log(N+1)+Q)$ for $Q$ queries.

## References

* [Chan and He, Section 5](https://arxiv.org/pdf/2110.02503) give a density-based $O(U^2\log U+T)$ bound. See also the [official contest editorial](https://atcoder.jp/contests/ndpc/editorial/20049?lang=ja) and [ZenReKkyo’s tighter candidate bound](https://zrkkkk.hatenablog.com/entry/2026/09/09/202948).
* [Deng, Mao and Zhong, Sections 3–5](https://arxiv.org/pdf/2202.13484) use lexicographic substructure, small supports, propagation along existing weights and witness recovery. Their Theorem 5.2 gives $O(C(U)\log^3 U+T\log^2 U)$ for min-plus convolution cost $C(U)$.

## Our contribution

The static algorithm combines an oriented graph of optimal pairs with a counting argument that limits each late state to at most two transitions. Both rules use the same predecessor chain, which records the largest selected weight at each state. The [triple extension](triples.en.md) also gives a [single-convolution reduction](convolution.en.md).

The [online algorithm](adaptive.en.md) inserts an edge only when its pair wins a DP state. It uses suffix maxima of multiplicities to prune repeated weights. To our knowledge, combining this online pair graph with that pruning rule to achieve deterministic $O(n+U^2+T)$ time for all exact weights is new.
