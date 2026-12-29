# Lean 4 proofs for all-capacities unbounded knapsack

**English** · [简体中文](README.zh-CN.md) · [Repository](../README.md) · [Preprint v4](https://doi.org/10.5281/zenodo.25765300)

[`UK.all_capacities`](Knapsack.lean) proves exact-fill correctness and bounds on a mathematical model of the static and online **pair** algorithms. Both variants have a solution to the forward recurrence. Every solution gives the same canonical packing at each reachable weight, and no packing at unreachable weights. After the online retention test, the optimum value still agrees with the original instance. The packing itself may change on ties.

[Section 6 of the paper](https://zenodo.org/records/25765300/files/paper.pdf#page=12) gives the statement and derives both bounds. The [archived proofs and verification programs](https://zenodo.org/records/25765300/files/lean_proofs.zip?download=1) correspond to commit [`80ad47f`](https://github.com/qianwai/quadratic-unbounded-knapsack/tree/80ad47fb8ed04cebb12c7502d14ab2f3403344d6/formal).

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

## Triples and one convolution

[Theorems 4 and 5](https://zenodo.org/records/25765300/files/paper.pdf#page=14) appear on pp. 14–15 of preprint v4. [Section 7.1](https://zenodo.org/records/25765300/files/paper.pdf#page=16) describes the independent C++ check. All theorem names below are in the `UK` namespace. [Exact](Knapsack/Exact.lean) gives the common specification.

| Result | What Lean checks |
|---|---|
| [`all_triples`](Knapsack/TripleResults.lean) | For $U>0$, both recurrences have a unique solution with the exact answer at every weight. The online solution preserves values on the original input. |
| [Static](Knapsack/Triples.lean) · [Online](Knapsack/Online3.lean) | A light edge can be chosen arbitrarily. Otherwise degree orientation suffices. The online rule handles the three lightest predecessors with time-dependent registrations, promotions and marks. |
| [`max_witness`](Knapsack/Witness.lean) · [`decoded_essential`](Knapsack/Convolution.lean) | One masked max-plus convolution encodes the winning pair for each sum. Missing weights contribute nothing. The Euclidean remainder recovers the heavier endpoint even with negative values. Discarding a winning self-loop preserves every required distinct pair. |
| [`one_convolution`](Knapsack/TripleResults.lean) | Every vector satisfying `MaxPlus` yields a sparse graph sufficient for **both** static recurrences. No particular external convolution implementation is assumed. |
| [TripleLoad](Knapsack/TripleLoad.lean) · [Heavy](Knapsack/Heavy.lean) | At most $9t$ ordered registration charges through weight $t$. By time $r^3$ there are at most $24r^2$ promoted ordered pairs and $96r$ marked vertices. |
| [Scan3](Knapsack/Scan3.lean) · [TripleBudget](Knapsack/TripleBudget.lean) | At most three frequent weights at late states, logarithmic support at early states, bounded extension lists and total smaller-endpoint probes. |

[`convolution_work` and `online_work`](Knapsack/Growth.lean) bound `tripleWork` by

$$
n + A_{\mathrm{pair}} + 4T + 1 + 7680Uq,\qquad (q-1)^2\le 3U<q^2\le 12U.
$$

Here $A_{\mathrm{pair}}$ is supplied separately for pair preparation. With an external convolution of cost $C(U)$, take $A_{\mathrm{pair}}=C(U)$, giving $O(n+C(U)+U^{3/2}+T)$. Online, $A_{\mathrm{pair}}$ covers the singleton pair attempts. The cube cutoff $r$ is the least positive integer with $4U<r^3$. Only the static solver needs it at run time. The charge includes input, capacities, weight slots, pair incidences, oriented triangle checks or online pair probes, triple registrations, repeats and extension scans. It omits implementation overhead. The finer input-sensitive estimates in the paper are outside this bound.

## The 41-line solver

[`Cpp.forward_correct`](Knapsack/Execute.lean) starts from an empty numeric table with row zero set to $(0,0)$. It proves for **every** $T$ that an absent cell is unreachable, a finite value is attained and optimal, and its stored weight leads to the correct smaller cell. The proof uses the input before singleton filtering for the output specification.

1. [Pointers](Knapsack/Pointers.lean), [Visits](Knapsack/Visits.lean) and [Prefix](Knapsack/Prefix.lean) derive the run count, suffix maximum, exact decreasing scan and last weight from the settled prefix.
2. [Cells](Knapsack/Cells.lean), [Push](Knapsack/Push.lean) and [Numeric](Knapsack/Numeric.lean) prove the numeric recurrence by grouping proposals by target. [Lists](Knapsack/Lists.lean) proves that the scans select retained weights.
3. [Forward](Knapsack/Forward.lean), [Merge](Knapsack/Merge.lean) and [Execute](Knapsack/Execute.lean) prove an invariant for settled and pending cells. Incoming ties prefer the heavier witness. A singleton can replace an incoming proposal only on strict improvement.
4. [Machine](Knapsack/Machine.lean) bounds block subtractions, selected index expressions and candidate values under the documented range assumptions.

The forward pass is a mathematical model with integer values, optional cells and logical list membership. It recomputes auxiliary information from the prefix and consolidates duplicate proposals. Allocation, the C++ object model, machine instructions and the compiler are outside Lean. The [separate C++ symbolic check](cpp/README.md) covers the original solver body up to $T=8$. [Ordinary differential tests](../experiments.en.md) exercise larger inputs.
