# One max-plus convolution for the pair graph

**English** · [简体中文](convolution.md) · [Home](README.md)

The [static algorithm](static.en.md) spends $O(k^2)$ enumerating pairs of distinct weights. Given an integer max-plus convolution routine of cost $C(U)$ on arrays of length $U+1$, the pair version takes

$$
O(n+C(U)+U^{3/2}\log(U+1)+T).
$$

The [triple version](triples.en.md) needs **one convolution plus $O(n+U^{3/2}+T)$ additional work**. These bounds assume a representation of $-\infty$, room for $O(\log U)$ extra bits and constant-time arithmetic and comparisons on a constant number of machine words. Negating inputs and outputs converts between max-plus and min-plus.

## Recovering a witness

Merge equal weights, set $B=U+1$, and for each available weight $i$ define

$$
A_i=Bp_i+i,\qquad D_i=Bp_i.
$$

Set other entries, including index zero, to $-\infty$. Compute

$$
C_s=\max_{i+j=s}(A_i+D_j).
$$

For a finite result take the nonnegative remainder $i=C_s\bmod B$ and set $j=s-i$. A unit of value dominates any index difference. Both orders are present, so $i$ is the larger endpoint. This maximizes $(p_i+p_j,\max(i,j))$.

```cpp
// Start with best filled with zeros. Use wide integers for A, D and C.
for (int s=2; s<=2*U; ++s) if (C[s]!=NEG) {
    int i=int((C[s]%B+B)%B);
    if (i!=s-i) best[s]=i;
}
```

A winning self-loop leaves the entry empty. Two distinct weights in a chosen solution must win at their sum even against repeated weights, so this cannot remove a necessary edge. Orientation and propagation remain unchanged.

In [verify.cpp](verify.cpp), `convolved_pairs` uses direct max-plus convolution to check required edges and supply `tripleknap::solve(p,T,best)`. The contest implementation enumerates pairs by default. For a faster general convolution, supply an external implementation.

## Comparison

[Deng, Mao and Zhong, Section 4 and Theorem 5.2](https://arxiv.org/pdf/2202.13484) use several convolutions to compute small solutions, then propagate along existing weights. Their bound is $O(C(U)\log^3 U+T\log^2 U)$ and they also encode witnesses in low bits.

Here convolution finds only pairs. The graph generates larger distinct solutions. At large capacities only two frequent weights need consideration in the pair solver and three in the triple solver. This gives constant work per late capacity.

## Sparse inputs without convolution

Let $L=\log(U+1)$. After input preparation, pair enumeration costs $O(k^2)$, visiting existing weights costs $O(\min(T,U^{3/2})L+T)$, and scanning outgoing edges costs $O(\min(T,UL)\min(k,\sqrt U))$.

For $U=m^4$, $k=m^3$, $T=m^6$, this yields $O(m^6\log m)$ compared with $O(m^9)$ for ordinary DP. Scanning the top $\lceil U^2/t\rceil$ items by density, capped at $k$, takes $\Theta(m^8\log m)$ iterations. See the [sparse tests](experiments.en.md#sparse-weights).

## Adjusting the cutoff

For fixed integer $d\ge3$, take $R=\lfloor(dU)^{1/(d-1)}\rfloor+1$ and verify $R^{d-1}>dU$ with integer arithmetic. Selecting $dR$ items with at most $R$ copies per weight would yield $(R+1)^d>dRU+1$ or more distinct submultisets in a range of only $dRU+1$ sums. Thus at $s\ge dRU$, at most $d-1$ weights need to be tried. Early scans of present weights cost $O_d(U^{1+1/(d-1)}L)$ and outgoing scans are unchanged. The pair solver uses $d=3$ and the triple solver uses $d=4$.
