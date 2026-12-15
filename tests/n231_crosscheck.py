#!/usr/bin/env python3
"""n231: the Lean count formula against fbs-gyro-pipeline's lock_cert.py (pinned commit).

Lean (SwapDistance/CountFormula.lean, n231_count_formula): the number of 231 triples is
C(n,3) - sum_u C(s_u, 2), s_u the out-degrees of the lock tournament. This script reruns the
cross-check on seeded random point sets (n <= 12, d = 1..4, small integer coordinates so ties and
duplicate points are common) and checks, for each case:

  (1) py231(X, sigma), a pure-Python count that mirrors Lean's sandwich231Triples (positions
      i < j < k, lock(sigma_k, sigma_i), sigma_j incomparable to sigma_i and to sigma_k; lock =
      Pareto dominance, lower is better, identical points incomparable), equals
      C(n,3) - sum C(s,2) with s = lock_cert.scores_brute(X, sigma);
  (2) a pure-Python tournament (no numpy) has the same out-degrees as scores_brute;
  (3) py231 equals lock_cert.n231_brute(X, sigma)  (the matrix-product count);
  (4) py231 equals certify(X, sigma)["n231"], and certify's "certified" is (py231 == 0), when the
      C++ kernel is available (certify calls it); this part is skipped, not passed, without a
      compiler. (The kernel itself is checked in tests/cpp_kernel_check.py.)

Run as pytest (python -m pytest tests/n231_crosscheck.py) or as a script
(python tests/n231_crosscheck.py --pin .pin/fbs-gyro-pipeline --expect-sha <sha>).
"""
import argparse
import random
import sys
import unittest
from itertools import combinations
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import n231_common as C  # noqa: E402

SEED = 231
CASES = 6000
N_MAX = 12


def dominates(u, v):
    """u dominates v: u <= v in every coordinate and u != v as a point."""
    return all(a <= b for a, b in zip(u, v)) and any(a < b for a, b in zip(u, v))


def py_scores(X, sigma):
    """Out-degrees of the lock tournament: dominator first, incomparable pairs as sigma orders them."""
    n = len(X)
    pos = {u: p for p, u in enumerate(sigma)}
    pts = [tuple(int(c) for c in row) for row in X]
    s = [0] * n
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            if dominates(pts[u], pts[v]):
                s[u] += 1
            elif not dominates(pts[v], pts[u]) and pos[u] < pos[v]:     # incomparable
                s[u] += 1
    return s


def py231(X, sigma):
    """Mirror of Lean's sandwich231Triples."""
    pts = [tuple(int(c) for c in X[u]) for u in sigma]       # point at each position
    n = len(pts)
    inc = [[not dominates(pts[a], pts[b]) and not dominates(pts[b], pts[a]) for b in range(n)]
           for a in range(n)]
    return sum(1 for i, j, k in combinations(range(n), 3)
               if dominates(pts[k], pts[i]) and inc[i][j] and inc[j][k])


def choose2(s):
    return s * (s - 1) // 2


def run_formula(lc, cases=CASES, seed=SEED):
    rng = random.Random(seed)
    stats = dict(cases=0, positive=0, zero=0, with_ties=0, with_dups=0, by_d={}, max_n231=0)
    for _ in range(cases):
        X, sigma = C.random_case(rng, N_MAX)
        n, d = X.shape
        sc = lc.scores_brute(X, sigma)
        formula = n * (n - 1) * (n - 2) // 6 - int(sum(choose2(int(s)) for s in sc))
        got = py231(X, sigma)
        tag = f"n={n} d={d} sigma={sigma} X={X.tolist()}"
        assert got == formula, f"py231 {got} != C(n,3) - sum C(s,2) = {formula}: {tag}"
        assert py_scores(X, sigma) == [int(s) for s in sc], f"python tournament != scores_brute: {tag}"
        assert got == lc.n231_brute(X, sigma), f"py231 {got} != n231_brute: {tag}"
        stats["cases"] += 1
        stats["positive" if got else "zero"] += 1
        stats["max_n231"] = max(stats["max_n231"], got)
        stats["by_d"][d] = stats["by_d"].get(d, 0) + 1
        stats["with_dups"] += len({tuple(r) for r in X.tolist()}) < n
        stats["with_ties"] += any(len(set(X[:, t].tolist())) < n for t in range(d))
    return stats


def run_certify(lc, cases=CASES // 2, seed=SEED + 1):
    rng = random.Random(seed)
    stats = dict(cases=0, certified=0, uncertified=0)
    for _ in range(cases):
        X, sigma = C.random_case(rng, N_MAX)
        cert = lc.certify(X, sigma)
        want = py231(X, sigma)
        tag = f"n={len(X)} sigma={sigma} X={X.tolist()}"
        assert cert["n231"] == want, f"certify n231 {cert['n231']} != {want}: {tag}"
        assert cert["certified"] == (want == 0), f"certified {cert['certified']} but n231 = {want}: {tag}"
        assert cert["broken"] == lc.broken_brute(X, sigma), f"certify broken != broken_brute: {tag}"
        stats["cases"] += 1
        stats["certified" if cert["certified"] else "uncertified"] += 1
    return stats


def _report(name, stats):
    print(f"{name}: " + ", ".join(f"{k}={v}" for k, v in stats.items()))


def test_formula_matches_lock_cert():
    stats = run_formula(C.load_lock_cert())
    _report("n231 formula", stats)
    assert stats["positive"] > 500 and stats["zero"] > 500          # both outcomes exercised
    assert stats["with_dups"] > 500 and stats["with_ties"] > 3000   # ties and duplicates exercised
    assert set(stats["by_d"]) == {1, 2, 3, 4}


def test_certify_n231_matches():
    stats = run_certify(C.kernel())            # SkipTest (pytest: skipped) without a C++ compiler
    _report("certify n231", stats)
    assert stats["certified"] > 100 and stats["uncertified"] > 100


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pin")
    ap.add_argument("--expect-sha")
    ap.add_argument("--cases", type=int, default=CASES)
    ap.add_argument("--seed", type=int, default=SEED)
    args = ap.parse_args()
    lc = C.load_lock_cert(args.pin, args.expect_sha)
    _report("n231 formula", run_formula(lc, args.cases, args.seed))
    try:
        lc = C.kernel(args.pin, args.expect_sha)
    except unittest.SkipTest as e:
        print(f"certify n231: SKIPPED ({e})")
        return
    _report("certify n231", run_certify(lc, args.cases // 2, args.seed + 1))


if __name__ == "__main__":
    main()
