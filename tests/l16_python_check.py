#!/usr/bin/env python3
"""L16: check the fbs-gyro-pipeline's concrete Python gate against the Lean `gate`.

Reads fixture lines from `lake exe gate_diff_test --fixtures` on stdin (one per line)

    n;sigma;key;gate;crossInv        (arrays as digit strings, 0-indexed one-line)

where `gate` = Lean's `gate f sigma` and `crossInv` = |crossInv f sigma|, for every
(ranking, key) case of the Lean test (see Test/GateDiff.lean for the family), and checks the
pipeline functions, imported from a checkout pinned at a commit:

  fbs_gyro/layer_gate.py::gate_layer(sigma, layer)       (stable sort of sigma by layer)
  fbs_gyro/layer_gate.py::layer_distance(sigma, layer)   (Fenwick count of inverted pairs)

with `layer[i] = key[i] + 1` (the pipeline numbers layers from 1). For each case:

  (1) gate_layer(sigma, layer) == Lean's gate f sigma   (list of row ids, position 0 first)
  (2) layer_distance(sigma, layer) == |crossInv f sigma|
  (3) the adjacent-swap count: bubble-sorting sigma into gate_layer's output by adjacent
      swaps of out-of-order neighbours takes exactly |crossInv f sigma| swaps. (The pipeline
      has no loop that swaps adjacent items to reach the gate; the swap count it reports for
      the gate is the closed form (2). This test-side loop is the literal swap count.)

Exit code 1 and a message on the first mismatch; with --keep-going, count all of them.
"""
import argparse
import subprocess
import sys


def swaps_to_reach(sigma, target):
    """Adjacent swaps used by bubble sort to turn `sigma` into `target` (a ranking of the same items)."""
    rank = {item: pos for pos, item in enumerate(target)}
    a = [rank[x] for x in sigma]
    swaps = 0
    n = len(a)
    for end in range(n - 1, 0, -1):
        for i in range(end):
            if a[i] > a[i + 1]:
                a[i], a[i + 1] = a[i + 1], a[i]
                swaps += 1
    assert a == sorted(a)
    return swaps


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pin", required=True, help="checkout of fbs-gyro-pipeline")
    ap.add_argument("--expect-sha", required=True, help="commit the checkout must be at")
    ap.add_argument("--keep-going", action="store_true")
    args = ap.parse_args()

    head = subprocess.check_output(["git", "-C", args.pin, "rev-parse", "HEAD"], text=True).strip()
    if head != args.expect_sha:
        sys.exit(f"pin is at {head}, expected {args.expect_sha}")
    sys.path.insert(0, args.pin)
    from fbs_gyro.layer_gate import gate_layer, layer_distance

    cases = bad = 0
    by_n = {}
    for line in sys.stdin:
        n_s, sig_s, key_s, out_s, cross_s = line.rstrip("\n").split(";")
        n, cross = int(n_s), int(cross_s)
        sigma = [int(c) for c in sig_s]
        layer = [int(c) + 1 for c in key_s]
        lean_gate = [int(c) for c in out_s]
        cases += 1
        by_n[n] = by_n.get(n, 0) + 1
        got = gate_layer(sigma, layer)
        problems = []
        if got != lean_gate:
            problems.append(f"gate_layer {got} != Lean gate {lean_gate}")
        d = layer_distance(sigma, layer)
        if d != cross:
            problems.append(f"layer_distance {d} != |crossInv| {cross}")
        s = swaps_to_reach(sigma, got)
        if s != cross:
            problems.append(f"adjacent swaps to gate_layer's output {s} != |crossInv| {cross}")
        if problems:
            bad += 1
            print(f"MISMATCH n={n} sigma={sigma} layer={layer}: " + "; ".join(problems), file=sys.stderr)
            if not args.keep_going:
                sys.exit(1)
    if cases == 0:
        sys.exit("no fixture lines on stdin")
    print(f"l16: {cases} cases, {bad} mismatches; per n: " + ", ".join(f"{k}:{v}" for k, v in sorted(by_n.items())))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
