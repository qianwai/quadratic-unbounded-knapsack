# 41 行代码求解完全背包

[English](README.md) · **简体中文**

**[在线演示](https://qianwai.github.io/quadratic-unbounded-knapsack/zh/)** · [41 行源码](adaptive.hpp) · [论文与摘要](https://qianwai.github.io/quadratic-unbounded-knapsack/paper/) · [PDF 原文](https://qianwai.github.io/quadratic-unbounded-knapsack/paper/paper.pdf) · [Lean 4 证明](formal/README.zh-CN.md) · [实验](experiments.md) · [引用](#引用方式)

[![论文 DOI](docs/preprint-doi.svg)](https://doi.org/10.5281/zenodo.25765300)
[![软件 DOI](docs/software-doi.svg)](https://doi.org/10.5281/zenodo.25712483)
[![Lean proofs](https://github.com/qianwai/quadratic-unbounded-knapsack/actions/workflows/lean.yml/badge.svg)](https://github.com/qianwai/quadratic-unbounded-knapsack/actions/workflows/lean.yml)

给定 $n$ 种物品，每种可以取无限件。求从 $0$ 到 $T$ 的**每个容量恰好装满**时的最大价值，并还原最优方案。重量为正整数，最大值为 $U$。允许负价值、缺失重量和不可达的容量。

[41 行 C++17 核心函数](adaptive.hpp) 一边填表，一边为最优物品对建图。确定性**时间 $O(n+U^2+T)$，空间 $O(U+T)$**。只需 GNU C++ 标准库。

[![容量 7 由 3、2、2 拼成，最优价值为 11](docs/packing-zh.svg)](https://qianwai.github.io/quadratic-unbounded-knapsack/zh/)

## 我们的创新

我们提出了一种求解全容量完全背包的新算法。对于重量互异的方案，算法通过最优重量对构成的图寻找可以添加的物品。对于含重复重量的方案，[在线版](adaptive.md)利用各重量出现次数的后缀最大值，筛选需要再次尝试的物品。

**据我们所知，这是首个在确定性 $O(n+U^2+T)$ 时间内求出所有容量恰好装满时最优值的完全背包算法。**

## 运行示例

重量 2、3、4 的物品价值分别为 3、5、6。在容量 4，两个重量 2 的物品和单件重量 4 的价值相同，算法会删掉这件可替代的物品。容量 7 的最优价值是 **11**，还原出的重量为 **3 + 2 + 2**。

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

将 [example.cpp](example.cpp) 与 [adaptive.hpp](adaptive.hpp) 放在同一目录。在仓库根目录使用 GNU C++17 运行示例和快速对拍。

```sh
g++ -std=c++17 -O2 example.cpp -o example
./example
g++ -std=c++17 -O2 verify.cpp -o verify
./verify
```

| 字段 | 含义 |
|---|---|
| `p[w]` | 重量 `w` 对应的最高价值。缺失重量填 `NONE`，下标 0 不使用。 |
| `f[s].first` | 恰好装满容量 `s` 的最大价值，不可达时为 `NONE`。 |
| `f[s].second` | 还原方案时要减去的重量。还原前先判断容量是否可达。 |

如果**允许剩余容量**，对精确答案取前缀最大值，记下取得最大值的容量即可还原。求**最少硬币数**时，每枚硬币的价值设为 $-1$，对可达答案取相反数。处理大数前请看[输入约定](adaptive.md#怎么调用)。

## 如何选择实现

| 用途 | 代码 | 推导 |
|---|---|---|
| 比赛里直接使用 | [adaptive.hpp](adaptive.hpp) | [在线删除可替代物品](adaptive.md) |
| 学习静态算法 | [lex.hpp](lex.hpp) | [最优对建图与两种高频重量](static.md) |
| 改进稀疏输入的上界 | [triples.hpp](triples.hpp) · [adaptive3.hpp](adaptive3.hpp) | [静态三元组](triples.md) · [在线三元组](adaptive3.md) |
| 接入已有的 max-plus 卷积 | [triples.hpp](triples.hpp) | [一次卷积建图](convolution.md) |
| 处理大容量询问 | [knapsack.hpp](knapsack.hpp) · [ndpc_n.cpp](ndpc_n.cpp) · [ndpc_lowmem.cpp](ndpc_lowmem.cpp) | [周期与滚动数组](static.md#6-滚动版和大容量询问) |

物品种类很少时，普通 DP 可能更快。[实验记录](experiments.md)列出了输入分布、计时和复现命令。

## 逐步看转移

[打开在线演示](https://qianwai.github.io/quadratic-unbounded-knapsack/zh/)，把重量 4 的价值从 6 调到 7。容量 7 的最优方案会从 **3 + 2 + 2** 变成 **4 + 3**，最优价值从 11 升到 12。切换在线版和静态版可以比较两种算法会尝试哪些转移。选择「分享」就能复制包含当前输入和容量的链接。

演示在浏览器内计算，用普通 DP 逐格核对容量 0 至 1000。[算法推导](adaptive.md) · [下载独立离线版](https://github.com/qianwai/quadratic-unbounded-knapsack/releases/download/v1.0.0/demo.html) · [离线版源码](demo.html)

## Lean 4 形式化证明

[预印本第 4 版第 6 节](https://zenodo.org/records/25765300/files/paper.pdf#page=12)给出形式化定理及计数模型。[二元组主定理](formal/Knapsack.lean)证明全容量精确解、$O(n+U^2+T)$ 操作计数和 $O(U+T)$ 逻辑存储上界。

- [定理 4](https://zenodo.org/records/25765300/files/paper.pdf#page=14)覆盖静态、在线三元组递推和单次 max-plus 卷积归约。物品对准备以外的[额外工作量](formal/Knapsack/Growth.lean)为 $O(n+U^{3/2}+T)$。
- [定理 5](https://zenodo.org/records/25765300/files/paper.pdf#page=15)对任意容量证明[向前更新模型](formal/Knapsack/Execute.lean)的最优值、可达性与方案还原。[原 C++ 函数体的符号检查](https://zenodo.org/records/25765300/files/paper.pdf#page=16)另行覆盖 $0\le U\le T\le 8$。任意规模下的源码等价性仍待证明。

[证明索引与复现命令](formal/README.zh-CN.md) · [下载第 4 版证明与验证程序](https://zenodo.org/records/25765300/files/lean_proofs.zip?download=1) · [C++ 符号检查说明](formal/cpp/README.zh-CN.md)

## 相关工作

[静态版证明](static.md#与已有工作的关系)对照了 [Chan 和 He](https://arxiv.org/pdf/2110.02503) 以及 [Deng、Mao 和 Zhong](https://arxiv.org/pdf/2202.13484) 的工作。相对于 Chan 和 He 的性价比剪枝算法，这里的时间上界少了一个对数因子。

## 引用方式

引用算法和证明时，请使用预印本第 4 版。使用代码或复现实验时，请同时引用软件存档。

| 引用对象 | 版本 | DOI |
|---|---|---|
| Boshu Wang，*All-Capacities Unbounded Knapsack in Deterministic $O(n + U^2 + T)$ Time* | [预印本第 4 版](https://zenodo.org/records/25765300) | [10.5281/zenodo.25765300](https://doi.org/10.5281/zenodo.25765300) |
| C++17 实现、验证程序及实验数据 | [v1.0.0](https://github.com/qianwai/quadratic-unbounded-knapsack/releases/tag/v1.0.0) · [`214501f`](https://github.com/qianwai/quadratic-unbounded-knapsack/tree/214501f65e9412faf77365565560bfd3028efb65) | [10.5281/zenodo.25712483](https://doi.org/10.5281/zenodo.25712483) |

[BibTeX 两条引用](citations.bib) · [CITATION.cff](CITATION.cff) · [论文所有版本](https://doi.org/10.5281/zenodo.25712304)
