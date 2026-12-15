#!/usr/bin/env python3
"""Differential test of the C++ kernel behind lock_cert.certify, against scores_brute.

fbs-gyro-pipeline (pinned commit) computes the lock tournament's out-degrees with the C++ kernel
fbs_gyro/fast/csrc/fbs_domcount.cpp (exported C function fbs_count_le: CDQ divide and conquer +
Fenwick tree), built by the pipeline's Makefile into fbs_gyro/_lib/libfbs_domcount.so and loaded
with ctypes by lock_cert._clib(). certify(X, sigma) -> tournament_scores(X, sigma) ->
count_le(...) -> fbs_count_le. The Lean proof (n231_count_formula) is about the scores of the
numpy reference lock_cert.scores_brute; this test is the link to the kernel. It checks, on seeded
random point sets with heavy ties and duplicate points:

  (1) fbs_count_le (via lock_cert.count_le) against a numpy weak-dominance count on random rank
      matrices with 1..6 columns;
  (2) lock_cert.tournament_scores(X, sigma) == (scores_brute(X, sigma), broken_brute(X, sigma));
  (3) lock_cert.broken_locks == broken_brute;
  (4) lock_cert.certify(X, sigma) == {certified: sorted scores are 0..n-1, broken, n231} where
      n231 = C(n,3) - sum C(s,2) of scores_brute and also equals n231_brute.

Small n (<= 12) hits the kernel's brute-force leaves only; the kernel has a recursive path
(LEAF = 48 in fbs_domcount.cpp) that needs more than 48 distinct points, so there are also
n up to 400 cases.

Without a C++ compiler the tests are skipped (SkipTest), not passed; with N231_REQUIRE=1 (CI) a
missing compiler is a failure. Run as pytest, or as a script
(python tests/cpp_kernel_check.py --pin .pin/fbs-gyro-pipeline --expect-sha <sha>).
"""
import argparse
import random
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import n231_common as C  # noqa: E402

SEED = 20231
COUNT_LE_CASES = 1500
SMALL, MID, LARGE = 2500, 1200, 150      # n <= 12, 13..70, 71..400


def count_le_ref(Y):
    """out[u] = #{v != u : Y[v] <= Y[u] in every column}."""
    return (Y[None, :, :] <= Y[:, None, :]).all(axis=2).sum(axis=1) - 1


def run_count_le(lc, cases=COUNT_LE_CASES, seed=SEED):
    rng = random.Random(seed)
    stats = dict(cases=0, max_n=0)
    for _ in range(cases):
        n, m = rng.randint(1, 160), rng.randint(1, 6)
        k = rng.choice([1, 2, 3, 5, 12, 50, 1000])
        Y = np.array([[rng.randrange(min(n, k)) for _ in range(m)] for _ in range(n)], dtype=np.int32)
        got, want = lc.count_le(Y), count_le_ref(Y)
        assert np.array_equal(got, want), f"fbs_count_le != numpy: n={n} m={m} Y={Y.tolist()}"
        stats["cases"] += 1
        stats["max_n"] = max(stats["max_n"], n)
    return stats


def check_case(lc, X, sigma, counters):
    n, d = X.shape
    tag = f"n={n} d={d} sigma={sigma} X={X.tolist()}"
    want = lc.scores_brute(X, sigma)
    wb = lc.broken_brute(X, sigma)
    sc, b = lc.tournament_scores(X, sigma)
    assert np.array_equal(sc, want), f"tournament_scores != scores_brute: {tag}\n  {sc.tolist()}\n  {want.tolist()}"
    assert b == wb, f"tournament_scores broken {b} != broken_brute {wb}: {tag}"
    assert lc.broken_locks(X, sigma) == wb, f"broken_locks != broken_brute: {tag}"
    formula = n * (n - 1) * (n - 2) // 6 - int((want * (want - 1) // 2).sum())
    cert = lc.certify(X, sigma)
    expect = {"certified": bool(np.array_equal(np.sort(want), np.arange(n))), "broken": wb, "n231": formula}
    assert cert == expect, f"certify {cert} != {expect}: {tag}"
    assert formula == lc.n231_brute(X, sigma), f"formula {formula} != n231_brute: {tag}"
    counters["cases"] += 1
    counters["certified" if cert["certified"] else "uncertified"] += 1
    counters["dup_cases"] += len({tuple(r) for r in X.tolist()}) < n
    counters["max_n"] = max(counters["max_n"], n)


def run_scores(lc, small=SMALL, mid=MID, large=LARGE, seed=SEED + 1):
    rng = random.Random(seed)
    counters = dict(cases=0, certified=0, uncertified=0, dup_cases=0, max_n=0)
    for count, lo, hi in ((small, 1, 12), (mid, 13, 70), (large, 71, 400)):
        for _ in range(count):
            check_case(lc, *C.random_case(rng, hi, lo), counters)
    return counters


def _report(name, stats):
    print(f"{name}: " + ", ".join(f"{k}={v}" for k, v in stats.items()))


def test_count_le_matches_numpy():
    stats = run_count_le(C.kernel())
    _report("fbs_count_le vs numpy", stats)


def test_tournament_scores_and_certify_match_brute_force():
    stats = run_scores(C.kernel())
    _report("kernel vs scores_brute", stats)
    assert stats["dup_cases"] > 1000 and stats["certified"] > 200 and stats["uncertified"] > 200
    assert stats["max_n"] > 48        # exercises the recursive (non-leaf) path of the kernel


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pin")
    ap.add_argument("--expect-sha")
    ap.add_argument("--scale", type=float, default=1.0, help="multiply every case count")
    args = ap.parse_args()
    try:
        lc = C.kernel(args.pin, args.expect_sha)
    except unittest.SkipTest as e:
        print(f"cpp kernel check: SKIPPED ({e})")
        return
    s = args.scale
    _report("fbs_count_le vs numpy", run_count_le(lc, int(COUNT_LE_CASES * s)))
    _report("kernel vs scores_brute", run_scores(lc, int(SMALL * s), int(MID * s), int(LARGE * s)))


if __name__ == "__main__":
    main()
