# 完全背包的 Lean 4 形式化证明

[English](README.md) · **简体中文** · [仓库首页](../README.zh-CN.md) · [第 3 版预印本](https://doi.org/10.5281/zenodo.25755182)

[主定理 `UK.all_capacities`](Knapsack.lean) 同时覆盖静态和在线**二元组**算法的数学递推、正确性、计数复杂度及逻辑存储上界。证明包括递推解的存在性，并证明每张满足递推的表在所有可达容量上都给出最优解。不可达容量没有对应方案。在线版删除同值可替代物品后，最优值保持不变，并列方案可能变化。

[论文第 6 节](https://zenodo.org/records/25755182/files/paper.pdf#page=11)给出了形式化定理与两个上界的推导。[随论文归档的证明源码](https://zenodo.org/records/25755182/files/lean_proofs.zip?download=1)对应提交 [`03b067f`](https://github.com/qianwai/quadratic-unbounded-knapsack/tree/03b067f445a2614238c819ffa2b17417837d4541/formal)。

## 本地复现

安装带 Lake 的 Lean 4.19.0。工程只用自带标准库，无需下载 Mathlib。在仓库根目录运行

```sh
cd formal
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) 打印主定理，列出关键引理的公理依赖，检查 `UK` 命名空间内每条定理的传递依赖。只允许 `propext`、`Classical.choice` 和 `Quot.sound`。[自动检查](../.github/workflows/lean.yml)还会扫描证明占位符。审计数字包含 Lean 自动生成的定理。

## 如何读主定理

- `Instance` 给出最大重量 $U$、允许出现的重量和整数价值。`Bag` 记录每个重量的件数。`Valid` 排除重量 0、缺失重量和超界重量。输入假定已按重量合并，单独计入读取 $n$ 条记录的线性费用。
- `online = false` 采用度数定向。`online = true` 在保留集合上读取已选中的二元组并永久标记顶点。[`retention_test`](Knapsack/Retention.lean) 证明保留集合与单件严格胜出的判断相符。[`live_iff`](Knapsack/Main.lean) 证明在线版只用已有表项即可覆盖必要转移。
- 对 $U>0$，定理给出满足 $(r-1)^2\le 3U<r^2$ 的阈值。对所有 $0\le t\le T$，`Exact` 保证可达性、最优性和按并列规则选出的方案唯一。[`compact`](Knapsack/DP.lean) 单独证明了用最优值和最大重量还原的依据。
- `operations` 上界为 $n+507U^2+3T$，计入输入、容量、重量、三角形状的物品对枚举上界、重复物品尝试与图扫描。[`slots`](Knapsack.lean) 按紧凑布局计入 $4T+12U+12$ 个逻辑存储单元。这是保守的数学计数，不能直接换算为机器指令数、运行时间或实际内存字节数。

## 证明索引

| 文件 | 验证内容 |
|---|---|
| [Core](Knapsack/Core.lean) · [Optimum](Knapsack/Optimum.lean) | 子多重集封闭性、不同子集和、字典序最优解的存在性和唯一性 |
| [Counting](Knapsack/Counting.lean) · [Frequency](Knapsack/Frequency.lean) | 混合进制编码、乘积不等式、带上限的计数及至多两种高频重量 |
| [Graph](Knapsack/Graph.lean) · [DP](Knapsack/DP.lean) | 静态转移、重复重量、在线两个前驱、递推和方案还原 |
| [Retention](Knapsack/Retention.lean) · [Suffix](Knapsack/Suffix.lean) | 单件筛选的严格比较、保值替换、后缀最大值的完整枚举与去重 |
| [Incidence](Knapsack/Incidence.lean) · [Marks](Knapsack/Marks.lean) | 每个和至多一对、度数和、标记点数量 |
| [Cost](Knapsack/Cost.lean) · [Bounds](Knapsack/Bounds.lean) | 逐状态及前缀计数、图扫描与重复转移次数 |
| [Main](Knapsack/Main.lean) · [总定理](Knapsack.lean) | 在线图、两种递推、所有容量的精确解与时间和空间计数 |
| [Period](Knapsack/Period.lean) | 支撑集的对数上界、最高性价比物品的周期性 |

## 证明边界

这里采用数学整数和按方案定义的递推。计数模型按每个状态实际选择的重量种数和图扫描长度收费，建图使用物品对枚举的统一上界。证明二次上界时用了较宽松的支撑集估计，标记点数量用累计度数直接证明。预印本中更细的稀疏参数界、三元组算法与卷积归约未包括在内。

紧凑还原、后缀最大值遍历分别有定理。尚未把 C++ 逐行对应到这些数学定义，也未验证指针维护、定长整数溢出、动态分配和真实内存占用。实现层面另见 [C++ 对拍](../experiments.md)。
