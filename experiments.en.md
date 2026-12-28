# Verification and benchmarks

**English** · [简体中文](experiments.md) · [Home](README.md)

These are local measurements on an AMD Ryzen 7 3700U under Windows with MSYS2 GCC 15.2. All times are in **milliseconds**. No online judge submissions are implied. Compiler flags, machine and input distribution affect the results.

## Correctness

[verify.cpp](verify.cpp) compares every capacity against ordinary $O(kT)$ DP. It checks values and largest weights for [static pairs](lex.hpp) and [triples](triples.hpp). For [online pairs](adaptive.hpp) and [triples](adaptive3.hpp), a separate DP determines which items survive before comparing tie choices. The [rolling solver](knapsack.hpp) is tested with pruning on and off, including reconstruction. Small instances also use exhaustive enumeration of the count vectors to check ties and [convolution witnesses](convolution.en.md).

The [full log](results/verify.txt) covers **117,247 instances and 24,546,674 capacities**, including 5,585,125 reachable states beyond the static cutoff. Exhaustive checks cover 10,155,911 multisets across 3,503 instances, 15,813 tied optima and 42,718 required edges. The suite checks 285,409 retained items. Cases include missing weights, zeros, equal densities, negative values, unreachable states, large cross products and repeated rolling-window wraparound.

## Everyday inputs

[everyday.cpp](everyday.cpp) samples $k-1$ distinct weights below $U$ and includes $U$. Random values are uniform from 1 to $10^6$. Correlated values are $10000w-\delta$ with $\delta$ from 0 to 9999. Coin values are $-1$. The seed is 40217. [Raw data](results/everyday.csv) report medians of five runs with `-O3 -march=native -DNDEBUG`, starting from the value array and including allocation, filtering and the full output table.

| Input | $k$ | $U$ | $T$ | $h$ | Online pairs | Online triples | Static | Rolling + pruning | DP | Filtered DP |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Random, exact | 10 | 100000 | 100000 | 10 | 3.83 | 9.79 | 2.80 | 7.74 | **0.38** | — |
| Random, exact | 1000 | 100000 | 100000 | 7 | **1.85** | 1.92 | 10.88 | 9.57 | 42.90 | — |
| Random, slack | 1000 | 100000 | 100000 | 3 | 1.42 | 1.49 | 10.50 | 9.14 | 37.28 | **0.58** |
| Correlated, slack | 1000 | 100000 | 100000 | 241 | **20.06** | 20.10 | 23.41 | 39.13 | 37.40 | 37.64 |
| Minimum coins | 1000 | 100000 | 100000 | 1000 | 49.97 | **37.39** | 67.40 | 81.56 | 41.05 | — |
| Correlated, slack | 2000 | 2000 | 100000 | 113 | **2.58** | 4.21 | 6.59 | 3.31 | 152.82 | 157.88 |
| Minimum coins | 2000 | 2000 | 100000 | 2000 | 5.71 | 6.08 | 4.93 | **4.00** | 160.49 | — |
| Random, exact | 1000 | 10000 | 1000000 | 6 | 18.71 | 16.82 | 21.79 | **4.15** | 1356.59 | — |
| Correlated, slack | 1000 | 10000 | 1000000 | 121 | 30.46 | 41.43 | 72.16 | **12.30** | 1400.69 | 1356.24 |

Each row repeats one fixed input. In row 2 only seven weights survive, with maximum 1050, 21 pairs tested and 14 edges. In row 5 every coin survives, with 248,215 pairs and 79,657 edges. When $T$ is much larger than $U$, rolling DP with period detection can be faster.

Slack allows unused capacity. Ordinary DP starts at zero everywhere. Filtered DP also removes items dominated by one lighter item, a rule that can fail for exact fill. Graph solvers add a zero-value filler of weight 1, counted in $h$ if retained. All tables are cross-checked. The last row of the raw file uses filtered DP as the reference.

## Sparse weights

Set $U=m^4$, $k=m^3$, $T=m^6$. [bench.cpp](bench.cpp) uses the same flags and five-run medians. [Timings](results/sparse.csv) include preprocessing, allocation and output, excluding comparison against ordinary DP. The density scan uses [ZenReKkyo’s candidate bound](https://zrkkkk.hatenablog.com/entry/2026/09/09/202948) with a moving pointer.

| Weights | $k$ | $U$ | $T$ | Static | Pruned graph | Density scan | DP |
|---|---:|---:|---:|---:|---:|---:|---:|
| Interval + 1 | 216 | 1296 | 46,656 | 1.01 | 1.40 | 4.63 | 8.05 |
| Scattered | 216 | 1296 | 46,656 | 1.56 | 3.03 | 5.68 | 10.17 |
| Interval + 1 | 512 | 4096 | 262,144 | 6.97 | 10.15 | 48.75 | 109.10 |
| Scattered | 512 | 4096 | 262,144 | 8.88 | 12.02 | 59.84 | 103.92 |
| Interval + 1 | 1000 | 10000 | 1,000,000 | **31.91** | 32.31 | 314.03 | 1353.32 |
| Scattered | 1000 | 10000 | 1,000,000 | **33.30** | 48.22 | 436.45 | 1350.35 |

### Candidate counts

[Counts](results/counts.csv) reconstruct attempts from the static predecessor table, including calls past $T$. The density scan counts $\sum_{t=1}^T\min(k,\lceil U^2/t\rceil)$ and ordinary DP counts $\sum_i(T-w_i+1)$. An attempt has different costs in different implementations.

| $U=10000,k=1000,T=10^6$ | Pair comparisons | Static `add` | Density scan | DP iterations |
|---|---:|---:|---:|---:|
| Interval + 1 | 499,500 | 1,965,367 | 330,708,889 | 990,509,500 |
| Scattered | 499,500 | 3,917,315 | 330,708,889 | 995,259,953 |

### Independent check

For the interval input, set $P=U^2+1$. Weight 1 has value zero and weights $i=U-k+2,\ldots,U$ have value $Pi-(U-i)^2$. For $t>0$ let $q=\lceil t/U\rceil$ and $d=qU-t$. If $d>q(k-2)$, use $q-1$ copies of weight $U$ and fill with ones. Otherwise split $d=aq+r$ as evenly as possible across $q$ items. The value is

$$
Pt-qa^2-r(2a+1).
$$

Equalizing minimizes squared losses. Their sum is at most $d^2<P$, whereas one filler loses $P$. Redistributing an extra large item across the remaining items until only $q$ remain cannot increase the loss. This formula checks every capacity independently.

The scattered input fixes 1 and $U$, samples the rest without replacement and subtracts a random integer from 0 to 222 from each intermediate value. The seed is 7128. In the two largest cases, respectively 958,851 and 792,369 capacities cannot be obtained by adding a best-density item to an optimum.

## Dense and degenerate inputs

[Full results](results/bench.csv) include both rolling variants, the [Chan–He](https://arxiv.org/pdf/2110.02503) exact-fill scan with cap $\lceil 2U^2/t\rceil$, and period detection. The forward scan tries ranks up to $\lceil U^2/(s+1)\rceil$ at $s$, covering each target $t=s+w\ge s+1$. It handles the best-density item separately to use the same pruning as the graph solver.

| Input | $U$ | $T$ | Graph | Pruned graph | Density scan | Pruned forward scan |
|---|---:|---:|---:|---:|---:|---:|
| Only $U-1,U$ | 3000 | 9,000,000 | 78.19 | 60.04 | 59.35 | 42.98 |
| Nearly linear | 4000 | 15,996,000 | 214.88 | 79.62 | 216.83 | 81.81 |
| Late period | 4000 | 15,996,000 | 229.44 | 124.61 | 227.75 | 95.93 |
| Linear + noise | 4000 | 15,996,000 | 270.63 | 80.77 | 241.29 | 118.77 |
| Quadratic loss | 4000 | 15,996,000 | 231.39 | 187.94 | 226.10 | 345.51 |
| Binary deficits | 4000 | 15,996,000 | 251.48 | 208.89 | 217.45 | 361.87 |

Ordinary DP took 42.77 ms with just two items. Forward scanning did well when periodicity began late. The last two cases required expanding 7,997,721 and 7,990,863 states, making the number of attempts per state important.

## Static pairs versus triples

Both versions return full value and largest-weight tables. Compare the [five-run](results/triples.csv) and [nine-run](results/triples9.csv) medians. The table uses the latter.

| Input | Static pairs | Static triples |
|---|---:|---:|
| Scattered, $U=4096,T=262144$ | 8.27 | 14.68 |
| Interval + 1, $U=10000,T=10^6$ | 78.63 | 40.17 |
| Scattered, $U=10000,T=10^6$ | 33.55 | 39.09 |
| Quadratic loss, $U=4000,T=4\cdot10^6$ | 213.00 | 284.50 |
| Few valuable weights, $U=4000,T=4\cdot10^6$ | 105.26 | 98.58 |

Compare timings within the same run. The interval case varied from 31.91 to 87.34 to 78.63 ms across runs, while the scattered case took 33.30, 34.77 and 33.55 ms. Static pairs won seven of nine cases in both direct comparisons.

## AtCoder N

[test_ndpc.py](test_ndpc.py) runs two [official examples](https://atcoder.jp/contests/ndpc/tasks/ndpc2026_n), 40 small full-table tests and seven inputs with $N=4000,Q=200000$. Each round checks 1.4 million large-case answers per implementation. [Standard](results/ndpc.txt) and [low-memory](results/lowmem.txt) times are three-run medians with `-O2` including startup and I/O.

| Full-size input | Standard | Low memory |
|---|---:|---:|
| Best weight 1 | 107.70 | 101.20 |
| Nearly linear | 196.01 | 114.90 |
| Late period | 219.26 | 208.13 |
| Many ties | 197.28 | 116.49 |
| Random deviations | 191.60 | 112.16 |
| Quadratic loss | 287.46 | 307.54 |
| Binary deficits | 288.81 | 346.92 |

Six cases use independent formulas. For random deviations the checker uses shortest paths on residues modulo $N$ with nonnegative costs $ip_N-Np_i$, minimizing weight on ties. Large queries allow completion with copies of $N$. Small ones use ordinary DP. Quadratic loss favors two nearby heavy weights, while binary deficits favor one repeated weight and several singletons.

The [online query solver](ndpc_adaptive.cpp) ran the same tests. Its [medians](results/ndpc_adaptive.txt) ranged from 110.31 to 528.11 ms. Its full predecessor table requires about 366 MiB in the main arrays at maximum size.

## Reproduction

Run from the repository root. On Windows, add `.exe` to executable paths as needed.

```sh
g++ -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS verify.cpp -o verify
./verify full
g++ -std=c++17 -O3 -march=native -DNDEBUG bench.cpp -o bench
g++ -std=c++17 -O3 -march=native -DNDEBUG everyday.cpp -o everyday
./everyday 5
./bench 5 sparse
./bench 5
./bench 5 triples
./bench 9 triples
./bench 1 counts
g++ -std=c++17 -O2 ndpc_n.cpp -o ndpc_n
python test_ndpc.py ./ndpc_n 3
g++ -std=c++17 -O2 ndpc_lowmem.cpp -o ndpc_lowmem
python test_ndpc.py ./ndpc_lowmem 3
g++ -std=c++17 -O2 ndpc_adaptive.cpp -o ndpc_adaptive
python test_ndpc.py ./ndpc_adaptive 3
```
