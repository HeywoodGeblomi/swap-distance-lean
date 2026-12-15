"""Shared helpers for tests/n231_crosscheck.py and tests/cpp_kernel_check.py.

* load_lock_cert(): import fbs_gyro.lock_cert from a checkout of fbs-gyro-pipeline pinned at a
  commit (default a3ea0d7, the same pin as the L16 test); refuses any other commit.
* kernel(): make sure the C++ kernel fbs_gyro/_lib/libfbs_domcount.so (source
  fbs_gyro/fast/csrc/fbs_domcount.cpp) exists, building it with the pipeline's own Makefile rule,
  and return lock_cert. Raises unittest.SkipTest (a pytest skip) if there is no C++ compiler.
* random_case(): the seeded random point sets and rankings.

Environment: FBS_PIN (checkout path, default <repo>/.pin/fbs-gyro-pipeline), PIN_SHA (expected
commit), CXX (compiler, default g++), N231_REQUIRE=1 (CI: a missing pin or compiler is a failure,
not a skip).
"""
import importlib
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

PIN_SHA = "a3ea0d736765fde445585aa24421f491f5727535"
REPO = Path(__file__).resolve().parents[1]
LIB_TARGET = "fbs_gyro/_lib/libfbs_domcount.so"


def required():
    return os.environ.get("N231_REQUIRE") == "1"


def _skip_or_fail(msg):
    if required():
        raise AssertionError(msg + " (N231_REQUIRE=1: this must not be skipped)")
    raise unittest.SkipTest(msg)


def pin_path(pin=None):
    return Path(pin or os.environ.get("FBS_PIN") or REPO / ".pin" / "fbs-gyro-pipeline").resolve()


def load_lock_cert(pin=None, expect_sha=None):
    pin = pin_path(pin)
    expect_sha = expect_sha or os.environ.get("PIN_SHA") or PIN_SHA
    if not (pin / "fbs_gyro" / "lock_cert.py").exists():
        _skip_or_fail(f"no fbs-gyro-pipeline checkout at {pin} (set FBS_PIN)")
    head = subprocess.check_output(["git", "-C", str(pin), "rev-parse", "HEAD"], text=True).strip()
    if head != expect_sha:
        sys.exit(f"pin is at {head}, expected {expect_sha}")
    if str(pin) not in sys.path:
        sys.path.insert(0, str(pin))
    return importlib.import_module("fbs_gyro.lock_cert")


def kernel(pin=None, expect_sha=None):
    """lock_cert with the C++ kernel loadable; builds it if needed, skips if it cannot."""
    lc = load_lock_cert(pin, expect_sha)
    pin = pin_path(pin)
    lib = pin / LIB_TARGET
    if not lib.exists():
        cxx = os.environ.get("CXX") or "g++"
        if shutil.which(cxx.split()[0]) is None:
            _skip_or_fail(f"no C++ compiler on this machine ({cxx!r}); kernel not built")
        if shutil.which("make") is not None:
            # the pipeline's own rule: $(CXX) -O3 -std=c++17 -fPIC -fvisibility=hidden -shared
            subprocess.run(["make", "-C", str(pin), f"CXX={cxx}", LIB_TARGET], check=True)
        else:                                          # no make: the same command by hand
            lib.parent.mkdir(exist_ok=True)
            subprocess.run([*cxx.split(), "-O3", "-std=c++17", "-fPIC", "-fvisibility=hidden", "-shared",
                            str(pin / "fbs_gyro/fast/csrc/fbs_domcount.cpp"), "-o", str(lib)], check=True)
    lc._LIB = None
    lc._clib()
    return lc


def random_case(rng, n_max, n_min=1):
    """(X, sigma): X an n x d integer array (small coordinates: heavy ties, repeated rows),
    sigma a ranking (list of row ids, position 0 first), as lock_cert expects. Lower is better."""
    import numpy as np

    n = rng.randint(n_min, n_max)
    d = rng.randint(1, 4)
    hi = rng.choice([1, 2, 2, 3, 3, 5, 8, 50])
    rows = [[rng.randrange(hi) for _ in range(d)] for _ in range(n)]
    if n >= 2 and rng.random() < 0.4:                 # force duplicate points
        for _ in range(rng.randint(1, max(1, n // 3))):
            rows[rng.randrange(n)] = list(rows[rng.randrange(n)])
    sigma = list(range(n))
    rng.shuffle(sigma)
    if rng.random() < 0.15:                           # a linear extension of dominance: n231 = 0
        sigma.sort(key=lambda i: rows[i])
    return np.array(rows, dtype=np.int64).reshape(n, d), sigma
