# Lean 4 proofs for all-capacities unbounded knapsack

**English** · [简体中文](README.zh-CN.md) · [Repository](../README.md) · [Preprint v3](https://doi.org/10.5281/zenodo.25755182)

[`UK.all_capacities`](Knapsack.lean) proves exact-fill correctness and bounds on a mathematical model of the static and online **pair** algorithms. Both variants have a solution to the forward recurrence. Every solution gives the same canonical packing at each reachable weight, and no packing at unreachable weights. After the online retention test, the optimum value still agrees with the original instance. The packing itself may change on ties.

[Section 6 of the paper](https://zenodo.org/records/25755182/files/paper.pdf#page=11) gives the statement and derives both bounds. The [archived proof sources](https://zenodo.org/records/25755182/files/lean_proofs.zip?download=1) correspond to commit [`03b067f`](https://github.com/qianwai/quadratic-unbounded-knapsack/tree/03b067f445a2614238c819ffa2b17417837d4541/formal).

## Reproduce

Install Lean 4.19.0 with Lake. The development uses only the bundled standard library. From the repository root run

```sh
cd formal
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the main statement, reports the dependencies of key lemmas and checks the transitive axioms of every theorem in the `UK` namespace. It allows `propext`, `Classical.choice` and `Quot.sound`. The [workflow](../.github/workflows/lean.yml) also checks for proof placeholders. The declaration count in the log includes Lean-generated theorems.

## Reading the theorem

* `Instance` specifies a positive maximum weight $U$, an availability predicate and integer prices. A `Bag` gives a natural multiplicity at each weight. `Valid` excludes zero, missing and out-of-range weights. Raw records are assumed grouped by weight. The accounting includes a separate linear charge $n$ for reading them.
* `online = false` uses degree orientation. `online = true` uses the reduced instance, pair membership in the table and permanent marks. [`retention_test`](Knapsack/Retention.lean) relates the reduced instance to the strict singleton comparison. [`live_iff`](Knapsack/Main.lean) proves the online recurrence using earlier selected pairs.
* For $U>0$ the theorem supplies a cutoff $r$ satisfying $(r-1)^2\le 3U<r^2$. For every $0\le t\le T$, `Exact` gives reachability, optimality and uniqueness after tie-breaking. [`compact`](Knapsack/DP.lean) justifies using the value and largest weight for reconstruction.
* The formal bound on `operations` is $n+507U^2+3T$. The charge counts input records, capacities, weight slots, a full triangular pair budget, repeated-weight attempts and graph scans. [`slots`](Knapsack.lean) budgets $4T+12U+12$ logical entries for a compact layout. These constants are conservative accounting bounds. They do not predict CPU cycles, allocated bytes or wall-clock time.

## Proof map

| Files | Result |
|---|---|
| [Core](Knapsack/Core.lean) · [Optimum](Knapsack/Optimum.lean) | Closure, distinct sums, existence and uniqueness of a lexicographic optimum |
| [Counting](Knapsack/Counting.lean) · [Frequency](Knapsack/Frequency.lean) | Mixed-radix injection, product inequality, capped multiplicities, at most two frequent weights |
| [Graph](Knapsack/Graph.lean) · [DP](Knapsack/DP.lean) | Static orientation, repeat selection, the two online predecessors, recurrence and compact witnesses |
| [Retention](Knapsack/Retention.lean) · [Suffix](Knapsack/Suffix.lean) | Strict deletion test, value preservation, exact suffix-maximum walk without duplicates |
| [Incidence](Knapsack/Incidence.lean) · [Marks](Knapsack/Marks.lean) | One pair per sum, degree sum and a quadratic charging argument for marked vertices |
| [Cost](Knapsack/Cost.lean) · [Bounds](Knapsack/Bounds.lean) | State and prefix charges, graph and repeat scan bounds |
| [Main](Knapsack/Main.lean) · [Final theorem](Knapsack.lean) | Live graph, both recurrences, exact answers, work and storage bounds |
| [Period](Knapsack/Period.lean) | Support logarithm and the large-query recurrence for a best-density item |

## Scope

The formalization uses mathematical integers and a declarative recurrence over packings. The operation count is defined on the selected states. In particular it charges each weight visited by a scan once and a pair budget for building the graph. The proof uses a coarser support estimate than the preprint for the quadratic bound, and a direct charging argument for marks. The sharper sparse-input bounds, triple algorithms and convolution reduction remain outside this development.

Theorems about the compact witness and the suffix walk are separate from a machine-level refinement proof. The repository does not verify the C++ source, pointer maintenance, fixed-width overflow, dynamic allocation or physical memory usage. Run the [C++ checks](../experiments.en.md) separately.
