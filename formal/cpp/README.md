# Checking the 41-line C++ solver

**English** · [简体中文](README.zh-CN.md) · [Lean proof map](../README.md) · [adaptive.hpp](../../adaptive.hpp)

## Reproduce

Use GNU C++17 with libstdc++, Python 3 and the pinned Z3 package. In a Python virtual environment, run these commands from the repository root.

```sh
python -m pip install z3-solver==5.5.0.0
python formal/cpp/check.py --through 8
```

Use `--through 6` for a quick check or `--from-t 8 --through 8` for the largest case alone. The [workflow](../../.github/workflows/lean.yml) runs the full check and the Lean audit independently.

| $T$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Verified paths across $U=0,\ldots,T$ | 1 | 3 | 7 | 15 | 37 | 95 | 413 | 1,701 | 11,619 |

The local GNU C++17 run covered **13,891 paths**. A path can represent many assignments. Counts can depend on how the standard library implements comparisons.

## What is quantified

For each $0\le U\le T\le8$, use a vector of length $U+1$ with index zero ignored. Each weight is either missing (exactly `NONE`) or has an integer price. Every feasible packing of weight at most $T$ must have total value strictly between $-2^{61}$ and $2^{61}$. The checker encodes this assumption by enumerating multiplicities. It includes ties, negative prices, gaps and the all-missing input.

[check.py](check.py) pins the normalized header digest and extracts the original function body into a temporary include. [trace.cpp](trace.cpp) runs both the native implementation and that body with prices replaced by affine expressions carrying a concrete sample. Every price comparison contributes a path condition. Lengths, indices and control flow are fixed once the outcomes are fixed. A change to the header requires a review of these assumptions.

For each path, the checker compares the native and traced tables on its sample, then asks Z3 whether **any** assignment on the path can violate the following obligations.

- Every attempted addition uses finite operands and produces a representable value, even if the proposal loses.
- The table starts at $(0,0)$. Each finite positive-capacity cell has an available weight and its value equals that price plus the value of the smaller cell. Every missing cell has witness zero.
- Every feasible one-item extension from a finite cell gives a lower bound on the reported optimum, using all original types. Together with reconstruction this proves exact-fill optimality and reachability by induction.

A path is excluded only after an unsatisfiable counterexample query. The final query must also prove that no assignment remains. Solver uncertainty, failed assertions and native mismatches fail the run.

## Scope

[Lean](../Knapsack/Execute.lean) separately proves the forward mathematical model for every horizon. The finite check trusts the instrumentation, libraries, compiler and Z3. It uses libstdc++ assertions and `-ftrapv` on the concrete replays. It does not certify arbitrary horizons at the source level, all C++ undefined behavior, allocation failures, compiler correctness or the exact choice among all valid witnesses.
