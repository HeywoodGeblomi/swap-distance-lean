#!/usr/bin/env python3
"""L16: check fbs-gyro-pipeline's gate against the Lean `gate`.

Reads fixture lines from `lake exe gate_diff_test --fixtures` on stdin (one per line)

    n;sigma;key;gate;crossInv

where `gate` = Lean's `gate f sigma` and `crossInv` = |crossInv f sigma|, for every
(ranking, key) case of the Lean test (see Test/GateDiff.lean for the family). Arrays are
concatenated decimal digits (`digits` in that file). Every entry of this family is a single
digit (`n ≤ 8`). A field is accepted only when it has length `n`; an entry `≥ 10`
(`n ≥ 11` for this 0-indexed family) cannot be split back out of that concatenation, and
the Lean emitter is unchanged.

The pipeline functions are imported from a checkout pinned at a commit:

  fbs_gyro/layer_gate.py::gate_layer(sigma, layer)         (stable sort of sigma by layer)
  fbs_gyro/layer_gate.py::layer_distance(sigma, layer)     (Fenwick count of inverted pairs)
  fbs_gyro/layer_gate.py::gate_layer_fast(sigma, layer)    (C++ stable counting sort)
  fbs_gyro/layer_gate.py::layer_distance_fast(sigma, layer) (C++ Fenwick count)

`gate_layer_fast` and `layer_distance_fast` call `fbs_gate_layer` and `fbs_layer_distance`
in `fbs_gyro/_lib/libfbs_layer_gate.so` (source `fbs_gyro/fast/csrc/fbs_layer_gate.cpp`).
`layer[i] = key[i] + 1` (the pipeline numbers layers from 1). For each case:

  (1) gate_layer(sigma, layer) == Lean's gate f sigma   (list of row ids, position 0 first)
  (2) layer_distance(sigma, layer) == |crossInv f sigma|
  (3) the adjacent-swap count: bubble-sorting sigma into gate_layer's output by adjacent
      swaps of out-of-order neighbours takes exactly |crossInv f sigma| swaps. (The pipeline
      has no loop that swaps adjacent items to reach the gate; the swap count it reports for
      the gate is the closed form (2). This test-side loop is the literal swap count.)
  (4) gate_layer_fast(sigma, layer) == Lean's gate f sigma
  (5) layer_distance_fast(sigma, layer) == |crossInv f sigma|

`--timeout SECONDS` is a wall-clock limit for this process. The first mismatch is the
earliest fixture line in this stream (fixtures come out in increasing `n`, then lexicographic
ranking order). Exit code 1 and a message on that mismatch; with --keep-going, count all of them.
"""
import argparse
import signal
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


def parse_digits(field, n, name):
    """One concatenated digit field. Length `n` is required, so a multi-digit entry is rejected."""
    if len(field) != n or any(c not in "0123456789" for c in field):
        sys.exit(
            f"fixture {name} {field!r} is not {n} digits; "
            "concatenated digits are unambiguous only while every entry is < 10 "
            "(n <= 10 for this 0-indexed family). The Lean emitter was not changed."
        )
    return [int(c) for c in field]


def arm_timeout(seconds):
    if seconds < 1:
        sys.exit("timeout must be a positive number of seconds")

    def _expire(signum, frame):
        sys.exit(f"l16: timed out after {seconds}s")

    signal.signal(signal.SIGALRM, _expire)
    signal.alarm(seconds)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pin", required=True, help="checkout of fbs-gyro-pipeline")
    ap.add_argument("--expect-sha", required=True, help="commit the checkout must be at")
    ap.add_argument("--timeout", type=int, required=True, metavar="SECONDS",
                    help="wall-clock limit for this run; exit 1 when it expires")
    ap.add_argument("--keep-going", action="store_true")
    args = ap.parse_args()
    arm_timeout(args.timeout)

    head = subprocess.check_output(["git", "-C", args.pin, "rev-parse", "HEAD"], text=True).strip()
    if head != args.expect_sha:
        sys.exit(f"pin is at {head}, expected {args.expect_sha}")
    sys.path.insert(0, args.pin)
    from fbs_gyro.layer_gate import (
        gate_layer,
        gate_layer_fast,
        layer_distance,
        layer_distance_fast,
    )

    # A non-empty call, so a missing libfbs_layer_gate.so fails here. The empty
    # ranking never loads the library (both fast functions return before the call).
    try:
        if gate_layer_fast([0], [1]).tolist() != [0]:
            sys.exit("gate_layer_fast rejected a one-element ranking")
        if layer_distance_fast([0], [1]) != 0:
            sys.exit("layer_distance_fast rejected a one-element ranking")
    except FileNotFoundError as e:
        sys.exit(str(e))

    cases = bad = 0
    by_n = {}
    for line in sys.stdin:
        parts = line.rstrip("\n").split(";")
        if len(parts) != 5:
            sys.exit(f"fixture line has {len(parts)} fields, expected 5: {line.rstrip()!r}")
        n_s, sig_s, key_s, out_s, cross_s = parts
        try:
            n, cross = int(n_s), int(cross_s)
        except ValueError:
            sys.exit(f"fixture n or crossInv is not an integer: {line.rstrip()!r}")
        sigma = parse_digits(sig_s, n, "sigma")
        key = parse_digits(key_s, n, "key")
        lean_gate = parse_digits(out_s, n, "gate")
        if any(x >= n for x in sigma):
            sys.exit(f"fixture sigma {sigma} has an entry >= n={n}")
        layer = [k + 1 for k in key]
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
        got_fast = gate_layer_fast(sigma, layer).tolist()
        if got_fast != lean_gate:
            problems.append(f"gate_layer_fast {got_fast} != Lean gate {lean_gate}")
        d_fast = layer_distance_fast(sigma, layer)
        if d_fast != cross:
            problems.append(f"layer_distance_fast {d_fast} != |crossInv| {cross}")
        if problems:
            bad += 1
            print(
                f"MISMATCH n={n} sigma={sigma} key={key} layer={layer}: " + "; ".join(problems),
                file=sys.stderr,
            )
            if not args.keep_going:
                sys.exit(1)
    if cases == 0:
        sys.exit("no fixture lines on stdin")
    signal.alarm(0)
    print(
        f"l16: {cases} cases, {bad} mismatches; "
        "gate_layer, layer_distance, gate_layer_fast, layer_distance_fast; per n: "
        + ", ".join(f"{k}:{v}" for k, v in sorted(by_n.items()))
    )
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
