# Static triples for sparse inputs

**English** · [简体中文](triples.md) · [Home](README.md)

[triples.hpp](triples.hpp) reduces work after the [pair graph](static.en.md) to $O(U^{3/2}+T)$. The total is **$O(n+k^2+U^{3/2}+T)$ time and $O(U+T)$ space** for $k$ distinct weights. If $n=k=U^{3/4}$ and $T=U^{3/2}$, this matches the linear output cost. Alternatively, [one max-plus convolution](convolution.en.md) can replace the pair enumeration.

Use the [same tie rule](static.en.md#one-integer-breaks-ties). Every submultiset of a chosen solution $X_t$ is itself chosen.

## Enumerate triangles

An edge is indexed by the sum of its endpoints. To check a proposed edge, also check that the stored endpoints match. For each vertex $i$, consider two distinct outgoing neighbors $j,k$. If $jk$ is an edge, we have a triangle. Each triangle is enumerated once at its lowest-ranked vertex. The graph has $O(U)$ edges and maximum outdegree $O(\sqrt U)$, so

$$
O\left(U+\sum_i(\deg^+(i))^2\right)=O(U^{3/2}).
$$

Keep one triple per sum, maximizing value and then the lexicographic order of the three weights sorted in descending order. At most $3U$ triples survive. Every three distinct weights of $X_t$ form a triangle and survive, since a better triple would improve $X_t$.

## Classify edges

For edge $e$ joining $i,j$, store the third weights of retained triples in `ext[i+j]`. There are at most $9U$ entries. Set $R=\lfloor\sqrt[3]{4U}\rfloor+1$ using integer arithmetic.

* A light edge has at most $R$ entries. Scanning them costs $O(U^{1/3})$.
* There are only $O(U^{2/3})$ heavy edges. Orient their graph again by degree **within the heavy graph**, breaking ties by weight. Its maximum outdegree is $O(U^{1/3})$. Store outgoing neighbors in `dense`.

## Generate distinct solutions

Generate singletons and pairs as in the static pair solver. In a distinct predecessor with at least two items, scan the list for any one light edge if one exists. Otherwise scan the heavy outgoing neighbors of the largest weight.

For a distinct target with at least three items and a light edge, remove an item $w$ outside that edge. The predecessor still contains a light edge. Whichever light edge it chooses, the triple formed with $w$ survived, so its list contains $w$. If every edge is heavy, remove the highest-ranked weight in the heavy orientation. Every remaining weight points to it.

## At most three late transitions

Selecting $4R$ items with at most $R$ copies of each weight would give at least $(R+1)^4>4RU+1$ distinct submultisets with sums in $[0,4RU]$, a contradiction. At most three weights occur at least $R$ times. Above $4RU$ some count exceeds $R$, so removing one copy leaves a frequent weight. Scan all present weights below the cutoff and only frequent ones via `big` and `jump` thereafter.

## Cost

Let $L=\log(U+1)$.

| Work | Time |
|---|---|
| Merge input and enumerate pairs | $O(n+U+k^2)$ |
| Enumerate triangles and build lists | $O(U+\min(k^3,U^{3/2}))$ |
| Scan present weights below $4RU$ | $O(U^{4/3}L)$ |
| Find a light edge and scan candidates at distinct states | $O(UL^3+U^{4/3}L)$ |
| Late states | $O(T)$ |

There are $O(UL)$ distinct states, each with $O(L)$ items. A double loop finds a light edge in $O(L^2)$. Singletons scan $O(U)$ original edges in total.

## Interface and checks

```cpp
#include "triples.hpp"
auto f = tripleknap::solve(p,T);
auto [value,largest] = f[T];
```

Use the [standard input format](adaptive.en.md#input). The optional third argument `best` has length $2U+1$ for $U=\min(T,\mathrm{size}(p)-1)$. Store the larger winning endpoint at each sum, or zero for no edge or a winning self-loop. Supplying it skips pair enumeration.

[verify.cpp](verify.cpp) compares full arrays and tests the convolution interface. A case with weights 1, 2, 4 and multiples of 10 from 100 through 410 forces the heavy branch at weight 7. With weights 4000, 3999, 3949 and values $-1$, the chosen solution at $110\cdot4000-1560$ has counts 50, 30, 30. All three exceed the threshold 26. See [measurements](experiments.en.md).
