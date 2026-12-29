# 完全背包的 Lean 4 形式化证明

[English](README.md) · **简体中文** · [仓库首页](../README.zh-CN.md) · [第 4 版预印本](https://doi.org/10.5281/zenodo.25765300)

[主定理 `UK.all_capacities`](Knapsack.lean) 同时覆盖静态和在线**二元组**算法的数学递推、正确性、计数复杂度及逻辑存储上界。证明包括递推解的存在性，并证明每张满足递推的表在所有可达容量上都给出最优解。不可达容量没有对应方案。在线版删除同值可替代物品后，最优值保持不变，并列方案可能变化。

[论文第 6 节](https://zenodo.org/records/25765300/files/paper.pdf#page=12)给出了形式化定理与两个上界的推导。[随论文归档的证明和验证程序](https://zenodo.org/records/25765300/files/lean_proofs.zip?download=1)对应提交 [`80ad47f`](https://github.com/qianwai/quadratic-unbounded-knapsack/tree/80ad47fb8ed04cebb12c7502d14ab2f3403344d6/formal)。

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

## 三元组和单次卷积

[第 4 版定理 4 和定理 5](https://zenodo.org/records/25765300/files/paper.pdf#page=14)见第 14–15 页。[第 7.1 节](https://zenodo.org/records/25765300/files/paper.pdf#page=16)介绍独立的 C++ 符号检查。下表定理均位于 `UK` 命名空间，[Exact](Knapsack/Exact.lean) 定义共同的答案规格。

| 结果 | Lean 核验的内容 |
|---|---|
| [`all_triples`](Knapsack/TripleResults.lean) | 对 $U>0$，两种递推都有唯一解，在每个容量上给出精确答案。在线筛选后最优值与原输入一致。 |
| [静态](Knapsack/Triples.lean) · [在线](Knapsack/Online3.lean) | 静态版可以任选一条轻边，没有轻边时按度数定向。在线版用不同时间的登记、重边和标记信息，覆盖删除三个最轻重量得到的前驱。 |
| [`max_witness`](Knapsack/Witness.lean) · [`decoded_essential`](Knapsack/Convolution.lean) | 单次 max-plus 卷积跳过缺失重量。用非负余数解码每个和的获胜对，即使价值为负也能恢复较大的端点。删除获胜自环后，所有必需的异重对仍保留。 |
| [`one_convolution`](Knapsack/TripleResults.lean) | 任意满足 `MaxPlus` 规格的结果向量都能生成稀疏图，同时保证静态二元组和静态三元组递推正确。外部卷积程序需自行满足该规格。 |
| [TripleLoad](Knapsack/TripleLoad.lean) · [Heavy](Knapsack/Heavy.lean) | 扫到容量 $t$ 时，有序登记计数至多 $9t$。到 $r^3$ 时，在线版至多有 $24r^2$ 条有向重边和 $96r$ 个标记顶点。 |
| [Scan3](Knapsack/Scan3.lean) · [TripleBudget](Knapsack/TripleBudget.lean) | 后期至多三种高频重量，早期支撑集大小为对数级。证明扩展表扫描次数及较小度数端点的累计探查次数上界。 |

[`convolution_work` 和 `online_work`](Knapsack/Growth.lean) 证明 `tripleWork` 的上界为

$$
n + A_{\mathrm{pair}} + 4T + 1 + 7680Uq,\qquad (q-1)^2\le 3U<q^2\le 12U.
$$

$A_{\mathrm{pair}}$ 单列物品对准备费用。静态版调用一次费用为 $C(U)$ 的卷积时，取 $A_{\mathrm{pair}}=C(U)$，得到 $O(n+C(U)+U^{3/2}+T)$。在线版的 $A_{\mathrm{pair}}$ 计入从单件状态尝试物品对的费用。$r$ 是满足 $4U<r^3$ 的最小正整数，只有静态版需要在运行时使用它。模型还计入输入、容量、重量槽位、边的端点、三角形检查或在线物品对探查、三元组登记、重复物品与扩展扫描。常数是保守的数学上界。这里未计实现开销，也未覆盖论文全部稀疏参数界。

## 41 行求解器

[`Cpp.forward_correct`](Knapsack/Execute.lean) 从只在容量零处填入 $(0,0)$ 的数值表开始，对**任意** $T$ 证明每个空表项恰好对应不可达容量，每个有限值都能由原输入达到且最优，记录的重量能带回正确的前驱表项。

1. [Pointers](Knapsack/Pointers.lean)、[Visits](Knapsack/Visits.lean) 和 [Prefix](Knapsack/Prefix.lean) 从定稿前缀推出连续件数、后缀最大值、严格递减的扫描顺序与末尾重量。
2. [Cells](Knapsack/Cells.lean)、[Push](Knapsack/Push.lean) 和 [Numeric](Knapsack/Numeric.lean) 按目标容量汇总候选值，证明数值递推。[Lists](Knapsack/Lists.lean) 证明扫描到的正重量均已保留。
3. [Forward](Knapsack/Forward.lean)、[Merge](Knapsack/Merge.lean) 和 [Execute](Knapsack/Execute.lean) 证明向前更新过程中已定稿表项和待定表项的不变量。普通候选同值时优先取较大的重量，单件只有严格增值时才能替换已有候选。
4. [Machine](Knapsack/Machine.lean) 在文档所列范围假设下，给出整段扣减、部分下标算式和候选价值的界。

Lean 模型使用数学整数、可空表项和逻辑集合，从前缀重建辅助信息，合并重复候选。动态分配、C++ 对象语义、机器指令和编译器仍在证明范围之外。[独立 C++ 符号检查](cpp/README.zh-CN.md)覆盖原函数体到 $T=8$，[常规对拍](../experiments.md)覆盖更大输入。
