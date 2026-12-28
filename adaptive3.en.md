# Online optimal triples

**English** · [简体中文](adaptive3.md) · [Home](README.md)

[adaptive3.hpp](adaptive3.hpp) uses the same interface as the [online pair solver](adaptive.en.md#input). It registers triples as DP finds them, skipping the triangle enumeration of the [static triple solver](triples.en.md).

Let $h$ count retained weights, $V$ be their maximum (1 if empty), $P$ count retained distinct pairs whose sum is at most $T$, and $E$ count pairs selected as solutions. The running time is

$$
O(n+T+P+E^{3/2}+V^{4/3}\log(V+1)).
$$

Since $E\le 2V$, $P\le h^2/2$ and $\log(V+1)=O(V^{1/6})$, this is $O(n+T+h^2+V^{3/2})$. Space is $O(T+V)$ plus the input table. Item selection, ties and repetitions follow the [pair proof](adaptive.en.md). Only distinct solutions need a new argument. A selected pair is uniquely identified by its sum.

## From pairs to triples

When $X_s$ is the pair $i,j$, insert edge $ij$ and scan the neighbors of whichever endpoint currently has smaller degree. For a distinct target $a<b<c$, both endpoints of $bc$ already have neighbor $a$ at $b+c$, since $a+b$ and $a+c$ came earlier. Either scan finds $a$.

With final degrees $d_i$, the scan count is at most $\sum_{ij}\min(d_i,d_j)$. Orient edges for analysis from smaller to larger final degree, breaking ties consistently. Outdegree is at most $\min(d,2E/d)\le\sqrt{2E}$ for degree $d>0$. Thus the sum is at most $\sum_i d_i\sqrt{2E}=O(E^{3/2})$. The code needs only current degrees.

## From triples to larger solutions

Whenever $X_s$ is exactly three distinct items, register each pair $u,v$ with the remaining weight $w$.

1. Append $w$ to `ext[u+v]` until its length $d$ reaches $d^3\ge s$. Then mark the edge heavy permanently and freeze its list.
2. Add each new heavy edge to the `dense` lists of its unmarked endpoints. When such a list reaches $d^3\ge s$, permanently mark its owner and append it to `high`.
3. For distinct predecessors with at least three items, let $a,b$ be the two lightest. Scan `ext[a+b]` if the edge is light. Otherwise scan `dense[a]` if $a$ is unmarked, or `high` if marked.

Let $a<b<c<d$ be the four lightest weights in a distinct target $X_t$. Set $s_1=t-a$, $s_2=t-b$, $s_3=t-c$. Since $a+b+c<a+b+d\le s_3<s_2<s_1$, the triple $a,b,c$ was registered before all three predecessors. Their lightest pairs are respectively $bc,ac,ab$.

If any of these pairs is light at its own predecessor, its list contains the missing item. Otherwise $ab$ was already heavy at $s_3$. At $s_1$, an unmarked $b$ finds $a$ in its heavy neighbors. If both are marked, `high` contains $a$. If only $b$ is marked, $a$ was unmarked at $s_2$ and finds $b$ there.

## Counting

Registrations occur only at $s\le3V$. Consider $q\le s<2q$ over powers of two.

* At most $6q$ entries have been contributed by triples so far. Each new heavy edge needs at least $q^{1/3}$ entries. Summing the geometric series gives $O(q^{2/3})$ heavy edges through this interval.
* Each newly marked vertex needs at least $q^{1/3}$ heavy edges, so $O(q^{1/3})$ vertices are marked in this interval and $O(V^{1/3})$ overall.
* Unfrozen lists satisfy $d^3<s\le3V$ at their last insertion. Each distinct state with at least three items tries $O(V^{1/3})$ new weights.

There are $O(V\log(V+1))$ distinct states. Taking $b=4$ in the [repetition bound](adaptive.en.md#counting-the-work) gives $O(T+V^{4/3}\log(V+1))$ for existing weights. Adding the pair work gives the stated bound.

## Tests

[verify.cpp](verify.cpp) independently determines retained singletons using ordinary DP, then checks values and largest weights. Its cases include targets 501 and 980 for the two marked-vertex branches, $15507=15500+1+2+4$ for three heavy edges with all three vertices marked, and decimal denominations 1, 10, 100, 1000 with value $-1$ for ties in suffix maxima. See the [verification log](results/verify.txt) and [timings](experiments.en.md#everyday-inputs).
