# Unbounded Knapsack in 41 Lines

**English** · [简体中文](README.zh-CN.md)

**[Interactive demo](https://qianwai.github.io/quadratic-unbounded-knapsack/)** · [41 lines of C++](adaptive.hpp) · [Paper and abstract](https://qianwai.github.io/quadratic-unbounded-knapsack/paper/) · [PDF](https://qianwai.github.io/quadratic-unbounded-knapsack/paper/paper.pdf) · [Lean 4 proofs](formal/README.md) · [Benchmarks](experiments.en.md) · [Cite](#citation)

[![Preprint DOI](docs/preprint-doi.svg)](https://doi.org/10.5281/zenodo.25765300)
[![Software DOI](docs/software-doi.svg)](https://doi.org/10.5281/zenodo.25712483)
[![Lean proofs](https://github.com/qianwai/quadratic-unbounded-knapsack/actions/workflows/lean.yml/badge.svg)](https://github.com/qianwai/quadratic-unbounded-knapsack/actions/workflows/lean.yml)

Find the maximum value for **every exact weight** from $0$ to $T$ and reconstruct an optimal packing. You can take unlimited copies of each item. Weights are positive integers, values can be negative, and some weights may be unreachable.

The [41-line C++17 solver](adaptive.hpp) runs in deterministic **$O(n+U^2+T)$ time** and **$O(U+T)$ space** for $n$ input items of maximum weight $U$. It builds a graph of optimal pairs as it fills the table. The implementation needs only the GNU C++ standard library.

[![Weights 3, 2 and 2 fill capacity 7 with optimal value 11](docs/packing.svg)](https://qianwai.github.io/quadratic-unbounded-knapsack/)

## Our contribution

We propose a new algorithm for all-target unbounded knapsack. It uses a graph of optimal weight pairs to extend packings with distinct weights. For repeated weights, the [online solver](adaptive.en.md) uses suffix maxima of item counts to decide which copies to try next.

**To our knowledge, this is the first algorithm for all-capacities unbounded knapsack to achieve deterministic $O(n+U^2+T)$ time for all exact-fill optima.**

## Try it

Items of weights 2, 3 and 4 have values 3, 5 and 6. At weight 4, two copies of weight 2 tie the single item, so the solver discards the single item. At weight 7 it returns **11** and reconstructs **3 + 2 + 2**.

```cpp
#include "adaptive.hpp"

int main() {
    using namespace adaptiveknap;
    std::vector<ll> p = {NONE, NONE, 3, 5, 6};
    auto f = solve(p, 7);
    if (f[7].first == NONE) return 1;
    std::cout << f[7].first << '\n';
    for (int s = 7; s > 0; s -= f[s].second)
        std::cout << f[s].second << ' ';
    std::cout << '\n';
}
```

Save [example.cpp](example.cpp) beside [adaptive.hpp](adaptive.hpp). From the repository root, run the example and the quick verification suite with GNU C++17.

```sh
g++ -std=c++17 -O2 example.cpp -o example
./example
g++ -std=c++17 -O2 verify.cpp -o verify
./verify
```

| Field | Meaning |
|---|---|
| `p[w]` | Best value for weight `w`. Use `NONE` for missing weights and ignore index 0. |
| `f[s].first` | Maximum value at exactly `s`, or `NONE` if unreachable. |
| `f[s].second` | Weight to subtract during reconstruction. Check reachability first. |

For capacity **at most** $s$, take prefix maxima over the exact values and remember which index won. For **minimum coin count**, give each coin value $-1$ and negate reachable answers. See [limits and input preparation](adaptive.en.md#input) before using large numbers.

## Which implementation should I use?

| Goal | Code | Explanation |
|---|---|---|
| Start with the online solver | [adaptive.hpp](adaptive.hpp) | [Discard replaceable items during DP](adaptive.en.md) |
| Learn the static algorithm | [lex.hpp](lex.hpp) | [Pair graph and two frequent weights](static.en.md) |
| Improve the bound for sparse inputs | [triples.hpp](triples.hpp) · [adaptive3.hpp](adaptive3.hpp) | [Static triples](triples.en.md) · [Online triples](adaptive3.en.md) |
| Use an existing max-plus convolution | [triples.hpp](triples.hpp) | [One convolution for the pair graph](convolution.en.md) |
| Handle large queries | [knapsack.hpp](knapsack.hpp) · [ndpc_n.cpp](ndpc_n.cpp) · [ndpc_lowmem.cpp](ndpc_lowmem.cpp) | [Periodicity and rolling storage](static.en.md#queries) |

For very few weights, ordinary DP can be faster. The [benchmark guide](experiments.en.md) includes the input distributions, timings and reproduction commands.

## Explore the transitions

[Open the demo](https://qianwai.github.io/quadratic-unbounded-knapsack/) and raise the value of weight 4 from 6 to 7. At capacity 7, the best packing changes from **3 + 2 + 2** to **4 + 3**, and the value rises from 11 to 12. Switch between the online and static solvers to compare their next moves. Use **Share** to copy a link to the current instance.

The demo runs in your browser and checks capacities 0 through 1,000 against ordinary DP. [Derivation](adaptive.en.md) · [Standalone offline version](https://github.com/qianwai/quadratic-unbounded-knapsack/releases/download/v1.0.0/demo.html) · [Offline source](demo.html)

## Lean 4 formalization

[Section 6 of preprint v4](https://zenodo.org/records/25765300/files/paper.pdf#page=12) states the formal results and defines the cost models. The [pair theorem](formal/Knapsack.lean) proves exact-fill correctness, $O(n+U^2+T)$ modeled work and $O(U+T)$ logical storage.

- [Theorem 4](https://zenodo.org/records/25765300/files/paper.pdf#page=14) covers static and online triples and the one-convolution reduction. [Additional work](formal/Knapsack/Growth.lean) beyond pair preparation is $O(n+U^{3/2}+T)$.
- [Theorem 5](https://zenodo.org/records/25765300/files/paper.pdf#page=15) proves optimality, reachability and reconstruction in the [numeric forward model](formal/Knapsack/Execute.lean) for every horizon. [Separate symbolic checks](https://zenodo.org/records/25765300/files/paper.pdf#page=16) cover the C++ body for $0\le U\le T\le 8$. Source equivalence for arbitrary horizons remains open.

[Proof map and build instructions](formal/README.md) · [Download v4 proofs and verification programs](https://zenodo.org/records/25765300/files/lean_proofs.zip?download=1) · [C++ symbolic checks](formal/cpp/README.md)

## Related work

The [static proof](static.en.md#references) compares the algorithm with [Chan and He](https://arxiv.org/pdf/2110.02503) and [Deng, Mao and Zhong](https://arxiv.org/pdf/2202.13484). The time bound removes a logarithmic factor relative to the density-based algorithm of Chan and He.

## Citation

Cite preprint v4 for the algorithm and proofs. If you use the implementation or reproduce the benchmarks, also cite the software archive.

| Work | Version | DOI |
|---|---|---|
| Boshu Wang, *All-Capacities Unbounded Knapsack in Deterministic $O(n + U^2 + T)$ Time* | [Preprint v4](https://zenodo.org/records/25765300) | [10.5281/zenodo.25765300](https://doi.org/10.5281/zenodo.25765300) |
| C++17 solvers, verification suite and benchmark data | [v1.0.0](https://github.com/qianwai/quadratic-unbounded-knapsack/releases/tag/v1.0.0) · [`214501f`](https://github.com/qianwai/quadratic-unbounded-knapsack/tree/214501f65e9412faf77365565560bfd3028efb65) | [10.5281/zenodo.25712483](https://doi.org/10.5281/zenodo.25712483) |

[BibTeX for both works](citations.bib) · [CITATION.cff](CITATION.cff) · [All preprint versions](https://doi.org/10.5281/zenodo.25712304)
