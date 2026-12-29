"""Bounded symbolic check of adaptive.hpp. Run with Python 3 and z3-solver."""
import argparse
import functools
import hashlib
import pathlib
import subprocess
import tempfile
import z3 as z

HERE = pathlib.Path(__file__).resolve().parent
NONE = -(1 << 61)
LIMIT = -NONE


def compile_tracer(tmp):
    header = (HERE.parent.parent / "adaptive.hpp").read_text(encoding="utf8")
    body = header[header.index("inline vector<"):header.index("} // namespace")].strip()
    digest = hashlib.sha256(header.encode()).hexdigest()
    # Re-audit the price operations before updating this pin.
    if digest != "7a9c847cc8a8ab49907dcbfdffb346358b3538476d6b03e31078031ecbb430dd":
        raise ValueError("The solver changed. Review trace.cpp before updating the header digest.")
    (tmp / "solve.inc").write_text(body + "\n", encoding="utf8")
    exe = tmp / "trace.exe"
    subprocess.run(["g++", "-std=c++17", "-O2", "-D_GLIBCXX_ASSERTIONS",
                    "-ftrapv", "-I", str(tmp), str(HERE / "trace.cpp"), "-o", str(exe)], check=True)
    return exe


def bags(t, u):
    if not u:
        if not t:
            yield ()
        return
    for n in range(t // u + 1):
        for rest in bags(t - n*u, u-1):
            yield rest + (n,)


def check(proc, t, u):
    # An absent type is exactly NONE. Other integers are unrestricted
    # except for the published representability condition on feasible totals.
    price = [z.IntVal(0)] + [z.Int(f"p{i}") for i in range(1, u+1)]
    domain = [p >= NONE for p in price[1:]]
    for target in range(1, t+1):
        for xs in bags(target, u):
            used = [(i, n) for i, n in enumerate(xs, 1) if n]
            finite = z.And([price[i] != NONE for i, _ in used])
            total = sum(n * price[i] for i, n in used)
            domain.append(z.Implies(finite, z.And(NONE < total, total < LIMIT)))
    explore = z.SolverFor("QF_LIA")
    verify = z.SolverFor("QF_LIA")
    for solver in (explore, verify):
        solver.add(*domain)

    @functools.lru_cache(None)
    def affine(s):
        k, *terms = s.split()
        v = z.IntVal(int(k))
        for term in terms:
            i, n = map(int, term.split(":"))
            v = v + n * price[i]
        return z.simplify(v)

    paths = 0
    while True:
        status = explore.check()
        if status == z.unsat:
            if not paths:
                raise RuntimeError("Empty input domain")
            return paths
        if status != z.sat:
            raise RuntimeError(explore.reason_unknown())
        sample = [explore.model().eval(p, model_completion=True).as_long() for p in price[1:]]
        print(t, u, *sample, file=proc.stdin, flush=True)
        conditions, bad, values, witness = [], [], [], []
        while True:
            row = proc.stdout.readline().strip()
            if row == "END":
                break
            if not row:
                raise RuntimeError(f"Tracer stopped on T={t}, prices={sample}")
            if row.startswith("F "):
                w, expr = row[2:].split(" ", 1)
                witness.append(int(w))
                values.append(affine(expr.rstrip(";")))
                continue
            a, b, _ = row[1:].split(";")
            x, y = affine(a), affine(b)
            if row[0] == "A":
                bad.extend([x == NONE, y == NONE, x + y <= NONE, x + y >= LIMIT])
            elif row[0] in ("L", "G"):
                conditions.append(x < y if row[0] == "L" else x >= y)
            else:
                raise ValueError(row)
        if len(values) != t+1 or witness[0] != 0:
            raise ValueError("Invalid table")
        bad.append(values[0] != 0)
        for s in range(1, t+1):
            v, w = values[s], witness[s]
            # Feasible reconstruction chain down to 0, or the unreachable marker.
            if not w:
                bad.append(v != NONE)
            elif 1 <= w <= min(s, u):
                bad.extend([price[w] == NONE, values[s-w] == NONE,
                            v != values[s-w] + price[w], v <= NONE, v >= LIMIT])
            else:
                raise ValueError((s, w, sample))
            # The independent Bellman inequalities use every original type.
            for i in range(1, min(s, u)+1):
                bad.append(z.And(price[i] != NONE, values[s-i] != NONE,
                                 v < values[s-i] + price[i]))
        path = z.simplify(z.And(conditions))
        if not z.is_true(explore.model().eval(path, model_completion=True)):
            raise RuntimeError("Sample does not satisfy recorded path")
        verify.push()
        verify.add(path, z.simplify(z.Or(bad)))
        status = verify.check()
        if status != z.unsat:
            error = verify.model() if status == z.sat else verify.reason_unknown()
            raise RuntimeError(f"Could not prove T={t}, U={u} on {path}: {status}, {error}")
        verify.pop()
        # Only exclude paths already proved safe. Exhaustion requires UNSAT.
        explore.add(z.Not(path))
        paths += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=6, choices=range(1, 13))
    parser.add_argument("--from-t", type=int, default=0)
    args = parser.parse_args()
    if not 0 <= args.from_t <= args.through:
        parser.error("invalid horizon range")
    print("Z3", z.get_version_string(), flush=True)
    with tempfile.TemporaryDirectory() as d:
        exe = compile_tracer(pathlib.Path(d))
        with subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True, encoding="ascii") as proc:
            try:
                for t in range(args.from_t, args.through+1):
                    counts = [check(proc, t, u) for u in range(t+1)]
                    print(f"T={t}, U=0..{t}: {counts}, {sum(counts)} paths verified", flush=True)
            finally:
                proc.stdin.close()
            if proc.wait() != 0:
                raise RuntimeError("Tracer failed")


if __name__ == "__main__":
    main()
