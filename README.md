# swap-distance-lean

Lean 4 formalization of the swap-distance theorem from
[HeywoodGeblomi/fbs-gyro-pipeline](https://github.com/HeywoodGeblomi/fbs-gyro-pipeline).

The pipeline states the tier-distance half in the README section "Min-swap line and the two targets"
(PR [#3](https://github.com/HeywoodGeblomi/fbs-gyro-pipeline/pull/3), merge `2c48980`).
The fairness half follows the informal argument in open PR
[#4](https://github.com/HeywoodGeblomi/fbs-gyro-pipeline/pull/4), checked against the
repository's own definitions of `Δ` and of a fair block.

## Theorem

Items are `Fin n`, ordered so that `i < j` means the reference ranking `rs` places `i`
before `j`. A ranking is a permutation `p : Equiv.Perm (Fin n)` in one-line notation:
position `i` holds item `p i`. The reference ranking is the identity.

The inversion set is

```text
Inv(p) = { (i, j) | i < j and j comes before i in p }
d(p)   = |Inv(p)|
```

`d(p)` is the Kendall distance from `rs` to `p`. An adjacent swap exchanges the
entries in positions `k` and `k + 1`. Swap paths are lists of those positions,
applied by `applySwaps` from `rs` and by `applyFrom` from an arbitrary ranking.
There is no separate path type.

For a tier function `f : Fin n → β` into a linear order,

```text
T_f = { p | f ∘ p is monotone }
V_f = { (i, j) | i < j and f i > f j }
```

**Part A.** For every `f`, the minimum of `d(p)` over `p ∈ T_f` is `|V_f|`, and the
minimum number of adjacent swaps from `rs` into `T_f` is the same number. The stable
sort by the key `(f i, i)` lies in `T_f`, has `Inv = V_f`, and is the unique closest
ranking in `T_f`.

The two pipeline targets are instances:

- **T_layers.** `f = ℓ`, so the layer sequence is non-decreasing. `|V_ℓ|` is `|V_layers|`.
- **T_front.** `f = [ℓ > 1]`, encoded as `0` on `{ℓ ≤ 1}` and `1` on `{ℓ > 1}`.
  When every layer is at least `1`, `V_f` is the README's `V_front`: pairs `rs` places
  with layer `> 1` before layer `1`.

**Part B.** Attributes are compared strictly. A tie contributes to neither side:
`sgn(x, y)` is `1`, `-1`, or `0`. `S(p)` is the sum of `sgn` over positions `i < j`,
and `Δ(p) = |S(p)|`. Fairness is the two-sided condition `Δ(p) ≤ Δ*`, not the
one-sided condition `S(p) ≤ Δ*`. One adjacent swap changes `S` by `-2`, `0`, or `+2`.

`K* = (Δ0 - Δ* + 1) / 2` in `ℕ`, which is `⌈(Δ0 - Δ*)/2⌉` when `Δ0 ≥ Δ*` and `0`
otherwise. The target `{Δ ≤ Δ*}` is non-empty if and only if it is reachable by
swaps from `rs`, and that happens exactly when

```text
1 ≤ Δ*  ∨  Even (S(rs))
```

This hypothesis is necessary: an odd `S` has odd `Δ` at every ranking, so `Δ* = 0`
is empty (`raw_target_empty_of_odd`). It is sufficient for Theorem A. It is also
exactly the repository's parity adjustment. For `Δ* = max(D, Δ0 mod 2)`,

- if `S(rs)` is even the disjunction holds outright;
- if `S(rs)` is odd then `Δ0` is odd, so `Δ0 mod 2 = 1` and `Δ* ≥ 1`.

Raw `D = 0` with odd `Δ0` is the case the adjustment exists to avoid. It is a
counterexample to using the unadjusted threshold, not to Theorem A.

**Theorem A.** Under that hypothesis, every fair ranking has `d ≥ K*`, and some
fair ranking has `d = K*` together with an adjacent-swap path from `rs` of that
length. So the minimum Kendall distance into `{Δ ≤ Δ*}` and the minimum adjacent-swap
distance from `rs` into that set are both `K*`.

**Composition.** On layers valued in `{1, 2, …}`, the non-front block is `{ℓ > 1}`.
The combined target is front-first, and the block's own attribute imbalance meets
`Δ ≤ Δ*` (absolute value, on the block, not on the full ranking). The minimum
adjacent-swap distance from `rs` into that target is `|V_front| + K*`, where `K*`
is computed from the block's own `Δ0`.

`K*` is not a layer-pair count. The decide checks below are the three smallest
witnesses from the PR #4 table (`ψ = 9/10`, `rs` the identity, `x = y`), plus the
`n = 3` chain's all-rows versus non-front split. A separate check records the tie
rule: at raw threshold `3`, attributes `(1,1,2,2)` have `K* = 1`, while the strict
order `(1,2,3,4)` has `K* = 2`.

| case | `K*` | `\|V_front\|` | `\|V_layers\|` | `\|V_layers\|` on non-front |
|---|---:|---:|---:|---:|
| `n = 4`, layers `1,2,3,4` | 1 | 0 | 0 | 0 |
| `n = 3`, layers `1,3,2` | 0 | 0 | 1 | 1 |
| `n = 2`, layers `2,1` | 0 | 1 | 1 | 0 |

## Gated and non-gated targets

`SwapDistance/Gated.lean`. `kdist σ τ` is the Kendall distance between two rankings
(`kdist 1 p = kendall p`, and `kdist σ τ = kendall (σ⁻¹ * τ)`), and it equals the
adjacent-swap distance from `σ` to `τ` (`kdist_swapDistance`). `π` is *between* `σ`
and `τ` when it keeps every relative order they agree on; that is exactly
`d(σ,τ) = d(σ,π) + d(π,τ)` (`between_iff_kdist_add`), and every vertex of a geodesic
is between its endpoints (`between_of_geodesic`).

Locks are an arbitrary relation `lock u v` (`u ≺_P v`, `u` must come first; for the
dominance poset, `u` dominates `v`). `L(P)` is `LinExt lock`. The layer function `ℓ`
is the repository's `ℓ : Fin n → ℕ`, with layer `1` the front, placed first;
`LayerCompat lock ℓ` is the hypothesis `u ≺_P v → ℓ u < ℓ v`, which peel layers satisfy.
`T_front` is `InTier (frontKey ℓ)` and `T_layers` is `InTier ℓ`, as in Part A.

| Theorem | Statement |
|---|---|
| `A_tier_gated` (`A_T_front`, `A_T_layers`) | For every block key `f` and every `σ`, the stable sort `gate f σ = σ * Tuple.sort (f ∘ σ)` lies in `T_f`, satisfies `d(σ,τ) = d(σ,π*) + d(π*,τ)` for all `τ ∈ T_f`, is the only ranking of `T_f` with that property, and `d(σ, T_f) = d(σ,π*) = \|crossInv f σ\|`, the cross-block pairs `σ` inverts. `gate f 1 = Tuple.sort f` |
| `B_linExt_convex` | `L(P)` is geodesically convex: anything between two linear extensions, in particular every vertex of every geodesic, is a linear extension |
| `B_LP_not_gated` | `n = 3`, `P = {1 ≺ 2}`, `σ = 231`: `123` and `312` are both at the minimum distance `2`, they are the only such points, `132` is at `3`, and no linear extension is a gate |
| `C_lock_preserving_retraction` | If `σ ∈ L(P)`, then `gate_front σ ∈ L(P) ∩ T_front`, `gate_layers σ ∈ T_layers ⊆ L(P)`, and every geodesic from `σ` to either gate stays in `L(P)` |
| `layer_distance_decomp` | `d(σ, T_layers) = \|brokenLocks σ\| + \|buryingInv ℓ σ\|`, attained by the layer gate |
| `LP_distance_sandwich` | `\|brokenLocks σ\| ≤ d(σ, L(P)) ≤ \|brokenLocks σ\| + \|buryingInv ℓ σ\|`, with `d(σ, L(P))` the least distance to a linear extension |
| `layer_distance_of_lock_preserving` | If `σ ∈ L(P)`, `d(σ, gate_layers σ) = \|buryingInv ℓ σ\|` |
| `tax_pos_iff_sandwich231`, `LP_distance_gt_broken_iff_sandwich231` | For locks that form a strict partial order (irreflexive, transitive): `d(σ, L(P)) > \|brokenLocks σ\|` iff `σ` has a 231 sandwich (positions `i < j < k`, `σ k ≺ σ i`, `σ j` incomparable to both), and `d(σ, L(P)) = \|brokenLocks σ\|` otherwise. The sandwich direction (`tax_pos_of_sandwich231`) needs no hypothesis. `B_witness_sandwich231`: the Theorem B witness is the sandwich |
| `tax_zero_of_le_two`, `LP_distance_eq_broken_of_le_two`, `tax_pos_fin3_iff`, `exists_tax_pos_fin3_iff`, `B_tax_pos_iff`, `B_tax_zero_of_ne`, `restrict_sandwich231_tax_zero` | The 231 sandwich is the unique inclusion-minimal obstruction to zero tax. On `n ≤ 2` items every strict partial order has `d(σ, L(P)) = \|brokenLocks σ\|` (`not_sandwich231_of_le_two`). On `n = 3`, `σ` has positive tax iff `σ = (v, w, u)` in one-line form for a lock `u ≺ v` with `w` incomparable to both (`sandwich231_fin3_iff`), so an order on three items has an obstruction iff it has exactly one lock: chains, two-lock orders and the empty order have zero tax on all of `S_3`. For `P = {1 ≺ 2}`, only `σ = 231` has positive tax. `restrictLock lock σ e` restricts `(P, σ)` along an order embedding of positions `e : Fin m ↪o Fin n` (kept positions become items `0, …, m-1`, the ranking becomes `1`). `sandwich231_iff_exists_restrict`: `σ` has a sandwich iff some 3-position restriction is one. Restricting to any proper subset of a sandwich's positions `{i, j, k}` gives zero tax |

`SwapDistance/Pareto.lean` discharges the abstract hypotheses for concrete point sets
`pts : Fin n → Fin d → α` (any linear order, e.g. `ℝ`), using fbs-gyro-pipeline's
convention: lower is better, `Dominates q p` is `q ≤ p` in every column and `<` in one,
identical points are incomparable. `domLock pts` is dominance and `peel pts` is the
longest-chain depth, `peel v = 1 + max peel of v's dominators` (`peel_eq`).
`peel_layerCompat` (dominance gives a strictly smaller layer), `peel_eq_one_iff` (layer
`1` = undominated), `peel_eq_of_eq` (identical points share a layer),
`exists_dominator_peel_pred`, and the corollaries `pareto_A_layers`, `pareto_A_front`,
`pareto_B_convex`, `pareto_C`, `pareto_layer_distance_decomp`,
`pareto_LP_distance_sandwich` and `pareto_tax_pos_iff_sandwich231` restate the results
with every lock and layer hypothesis discharged.

`brokenLocks σ` is the pairs `u ≺_P v` that `σ` ranks `v` first. `buryingInv ℓ σ` is the
incomparable pairs with `ℓ u < ℓ v` that `σ` ranks `v` first.

## Nested gates and certified projections

`SwapDistance/Nested.lean`. `GatedIn A B`: every `σ ∈ A` has `π ∈ B` with
`d(σ,τ) = d(σ,π) + d(π,τ)` for all `τ ∈ B`.

- `nested_gated_iff`: for strict partial orders `P ⊆ Q`, `L(Q)` is gated in `L(P)` iff there
  is no `u ≺_Q v` with `u ∥_P v` and a `w` that is `Q`-incomparable to both (`NewTriple`).
  `nested_gate_repair` gives the gate: the repair of `σ` to `Q`, at distance
  `|brokenLocks_Q σ|`. This characterization was not found in the sources checked.
- `gated_in_Sn_iff_weakOrder`: `L(Q)` is gated in `S_n` iff `Q` is a weak order
  (`u ≺ v → u ≺ w ∨ w ≺ v`). `B_not_gated_via_nested` recovers Theorem B.
- `layer_gated_in_LP`, `ff_gated_in_LP` and their Pareto instances: `T_layers` and
  `T_front ∩ L(P)` are gated in `L(P)` by the layer and front gates.
- `certified_projections`: if `σ` has no 231 sandwich, its repair `τs` is the unique
  nearest point of `L(P)`, lies between `σ` and `gate_layers σ`, has the same layer gate as
  `σ`, and `gate_front τs` is the gate and unique nearest point of `T_front ∩ L(P)` for `σ`, with `τs` between them.
  It also says that `gate_front τs` is the gate and unique nearest point of `T_front ∩ L(P)`
  for `τs`. `thm3_front_witness` rules out reading the front projection `π_FF(σ)` as the raw
  front gate `gate_front σ` (in the witness that raw gate is not in `L(P)`); it does not refute
  Theorem 3, which holds with `gate_front τs`.

## Out-degree certificate for 231 sandwiches

`SwapDistance/OutDegree.lean`, the certificate of fbs-gyro-pipeline `fbs_gyro/lock_cert.py`
(`certify`, PR #14). `lockTournament lock σ` orients a comparable pair along the lock (for
points: dominator first) and an incomparable pair as `σ` orders it, as in `scores_brute`.
`outDeg R u` is the number of `v` with `R u v`.

- `tournament_trans_iff_scores` (Landau, transitive case): an irreflexive relation that is
  total on distinct pairs is transitive iff its out-degrees are the multiset `{0, …, n − 1}`.
  `rel_iff_outDeg_lt_of_injective`: then `u → v` iff `v` has the smaller out-degree.
- `lockTournament_iff_repairRel`, `lockTournament_trans_iff_not_sandwich231`: for a strict
  partial order the tournament is the repair `repairRel`, and it is transitive iff `σ` has no
  231 sandwich (a sandwich at `i < j < k` is the 3-cycle `σ i → σ j → σ k → σ i`).
- `not_sandwich231_iff_outDeg`, `not_sandwich231_iff_sorted_outDeg`: no 231 sandwich iff the
  out-degrees are `{0, …, n − 1}` (as a multiset, and as the sorted list `List.range n`).
- `outDeg_cert_LP_distance`, `pareto_outDeg_cert`: if `m = d(σ, L(P))`, the out-degrees are
  `{0, …, n − 1}` iff `m = |brokenLocks σ|`; the Pareto version discharges the lock
  hypotheses for a point set.

## Count formula for 231 triples

`SwapDistance/CountFormula.lean`, the `n231` of `lock_cert.certify`:
`n231 = n*(n-1)*(n-2)//6 - sum(s*(s-1)//2)` over the lock tournament's out-degrees `s`, documented
there as the number of 231 triples and counted independently by `n231_brute`.

- `cyclicTriples R`: the 3-element subsets of `Fin n` carrying a 3-cycle `a → b → c → a` of `R`.
  `card_cyclicTriples_add_sum_choose_outDeg`, `card_cyclicTriples_eq`: for a tournament (total
  on distinct pairs, asymmetric) `|cyclicTriples R| + Σ_u C(outDeg R u, 2) = C(n, 3)`, so
  `|cyclicTriples R| = C(n, 3) − Σ_u C(outDeg R u, 2)`. A non-cyclic 3-set has exactly one vertex
  beating the other two; the proof is a bijection with the pairs `(u, P)`, `P` a 2-subset of `u`'s
  out-set.
- `sandwich231Triples lock σ`: the position triples `(i, j, k)` with `i < j < k`, `σ k ≺ σ i` and
  `σ j` incomparable to both, i.e. the witnesses of `Sandwich231` (`sandwich231_iff_nonempty`);
  this is what `n231_brute` counts. `card_sandwich231Triples`: for a strict partial order,
  `(i, j, k) ↦ {σ i, σ j, σ k}` is a bijection onto the cyclic 3-sets of `lockTournament lock σ`
  (each cyclic 3-set is exactly one 231 triple).
- `n231_count_formula`, `n231_eq_zero_iff_outDeg`, `pareto_n231_count_formula`: the number of 231
  triples is `C(n, 3) − Σ_u C(s_u, 2)` (also stated additively, without truncated subtraction), and
  it is `0` iff the out-degrees are `{0, …, n − 1}`; the Pareto version is for a point set with
  dominance (lower is better, identical points incomparable).

Scope: `α` is a `LinearOrder`, so float64 NaNs are excluded, as in `pareto_outDeg_cert`. The formula is
proved for the scores `scores_brute` computes. Two tests in CI (see [Tests](#tests)) link it to the
pipeline at `a3ea0d7`: `tests/n231_crosscheck.py` re-runs the cross-check of the formula and of a
pure-Python count of the triples against `lock_cert.py` (`scores_brute`, `n231_brute`, `certify`),
and `tests/cpp_kernel_check.py` compares the C++ kernel behind `certify`
(`tournament_scores`, `fbs_domcount.cpp`) with `scores_brute`. The kernel is **Tested, not proved**:
a differential test against `scores_brute`, not a proof.

## Lemma status

| Lemma | Statement | Status |
|---|---|---|
| L0 | Definitions, and decide checks of the four witness rows | Proved |
| L1 | One adjacent swap flips one pair; `d` changes by exactly `±1` | Proved |
| L2 | Every swap path from `rs` to `p` has length at least `d(p)` | Proved |
| L3 | If `p ≠ rs` there is an adjacent inversion, and a path of length `d(p)` exists | Proved |
| L4 | `V_f ⊆ Inv(p)` for every `p ∈ T_f`, so `d(p) ≥ \|V_f\|` | Proved |
| L5 | The key-sorted ranking is in `T_f` and has `Inv = V_f` | Proved |
| L6 | Part A, then the `T_front` and `T_layers` instances | Proved |
| L7 | An adjacent swap changes `S` by `-2 · sgn` of the swapped pair (a tie contributes `0`). Any swap path changes `S` by an even integer of absolute value at most twice its length, hence `Δ(rs) ≤ Δ(p) + 2 d(p)` | Proved |
| L8 | `S` has the same parity at every ranking. `S = N↗ − N↘` | Proved |
| L9 | `S > 0` gives a strict adjacent ascent, and `S < 0` gives a strict adjacent descent | Proved |
| L10 | `K* = 0` iff `Δ0 ≤ Δ*`, and dropping `Δ` by `2` drops `K*` by `1` while `Δ ≥ 2` | Proved |
| L11 | Every fair ranking has `d ≥ K*`. Feasibility is not required | Proved |
| L12 | While `Δ > Δ*` and the feasibility hypothesis holds, some adjacent swap decreases `K*` by exactly `1`, and repeating it reaches a fair ranking in `K*` swaps | Proved |
| L13 | Theorem A: minimum Kendall distance and minimum adjacent-swap distance into `{Δ ≤ Δ*}` both equal `K*` | Proved |
| L14 | In a front-first ranking the cross inversions are `V_front`, and the block inversions are the Kendall distance of the induced block ranking | Proved |
| L15 | The minimum adjacent-swap distance from `rs` into the combined target is `\|V_front\| + K*` | Proved |
| L16 | `gate_layer`, `layer_distance`, `gate_layer_fast`, and `layer_distance_fast` in `fbs_gyro/layer_gate.py` of fbs-gyro-pipeline at `a3ea0d7` (the fast pair is the C++ kernel `fbs_gyro/fast/csrc/fbs_layer_gate.cpp`) | Tested, not proved: for every `n ≤ 8` and every case of the key family below, both gates equal Lean's `gate f σ` and both distances equal `\|crossInv f σ\|`; the adjacent swaps that take `σ` to `gate_layer`'s output number `\|crossInv f σ\|` (see [Tests](#tests)) |

The exact identity `S(rs) − S(p) = 2 · Σ sgn` over `Inv(p)` is not a separate theorem.
L7's inequality is the path bound, which is what Theorem A uses. Constancy of
`N↗ + N↘` is not a separate theorem either; L8 records the parity of `S`, which is
the fact the feasibility hypothesis needs.

No lemma is left open. L16, the pipeline gate (`gate_layer`, `layer_distance`, and the C++
`gate_layer_fast` and `layer_distance_fast`), is not proved; it is covered by the exhaustive
`n ≤ 8` differential test described under [Tests](#tests).

## Build

Toolchain `leanprover/lean4:v4.35.0`, the same pin as
[proof-distance-lean](https://github.com/HeywoodGeblomi/proof-distance-lean).
Mathlib is the tag `v4.35.0`, whose own `lean-toolchain` is `v4.35.0`.

```bash
lake exe cache get
lake build
```

CI builds the project and rejects an unfinished proof anywhere in `SwapDistance.lean`,
`SwapDistance/` or `Test/`.

## Tests

Two exhaustive differential tests run in CI for every number of items `n ≤ 8`
(`lake exe gate_diff_test`, source `Test/GateDiff.lean`; enumerations in
`SwapDistance/Enum.lean`). Rankings are `Equiv.Perm (Fin n)`, 0-indexed, one-line, enumerated
in lexicographic order.

**Key family.** `gate` and `crossInv` read a key `f` only through the comparisons
`f i < f j` and `f i = f j`, and every such pattern (a weak order; there are `1, 1, 3, 13, 75, 541,
4683, 47293, 545835` of them for `n = 0..8`) has exactly one onto key `f : Fin n → Fin k`. The test
uses (A) every ranking × every weak order with at most `B(n)` blocks, `B(n) = n` for `n ≤ 6` (so
every pair), `B(7) = 3`, `B(8) = 2`; and (B) for `n = 7, 8`, every weak order × 8 rankings spread
over the lexicographic order (including the identity and the reverse). That is 28,207,510 cases.

1. **`gate f σ` against an independent spec.** The spec is a plain-array bucket pass (for each key
   value ascending, the items of `σ` with that key in `σ`'s order). Per case: `gate f σ` equals
   it; the output is a ranking, `f`-monotone and stable; `kdist σ (gate f σ)`, `|crossInv f σ|`,
   a directly counted pair count, and a recounted Kendall distance all agree. For `n ≤ 5` a brute
   force over all `n!` targets shows `gate f σ` is the *unique* nearest monotone ranking, at distance
   `|crossInv f σ|`, and the gate is unchanged for the order type `ℤ` with keys `3k - 7`.
2. **L16, the pipeline's gate against Lean.** `lake exe gate_diff_test --fixtures` streams the
   same cases with Lean's `gate f σ` and `|crossInv f σ|`. `tests/l16_python_check.py` imports
   the four functions from `fbs_gyro/layer_gate.py` and, with `layer = f + 1`, checks
   (1) `gate_layer(σ, layer)` equals Lean's `gate f σ`; (2) `layer_distance(σ, layer) = |crossInv f σ|`;
   (3) bubble-sorting `σ` into `gate_layer`'s output by adjacent swaps takes `|crossInv f σ|` swaps
   (the pipeline has no loop that swaps adjacent items to reach the gate, so this count is made by
   the test); (4) `gate_layer_fast(σ, layer)` equals Lean's `gate f σ`; (5)
   `layer_distance_fast(σ, layer) = |crossInv f σ|`. The fast pair is the C++ kernel
   `fbs_gate_layer` / `fbs_layer_distance` in `fbs_gyro/fast/csrc/fbs_layer_gate.cpp`. CI checks out
   fbs-gyro-pipeline at the pinned commit `a3ea0d736765fde445585aa24421f491f5727535` rather than
   vendoring a copy, builds only `fbs_gyro/_lib/libfbs_layer_gate.so` with that repo's Makefile
   (`make fbs_gyro/_lib/libfbs_layer_gate.so`), and the script refuses to run unless the checkout is
   at that commit. Each of the four shard runs stops if it is still going after 1200 seconds.
   Fixture arrays are concatenated digits. Every entry for `n ≤ 8` is one digit, and the checker
   accepts a field only when its length is `n`. An entry `≥ 10` (`n ≥ 11` for this 0-indexed family)
   cannot be recovered from that concatenation; `digits` in `Test/GateDiff.lean` is unchanged.

Two more tests run in CI against the same pinned checkout (`n231_common.py` holds the pin check
and the seeded point sets: integer coordinates in `[0, h)` with `h` from 1 to 50, 1–4 dimensions,
repeated rows, rankings that are random or a linear extension of dominance):

3. **`n231`, `tests/n231_crosscheck.py`** (seed 231). For 6000 cases with `n ≤ 12`: a pure-Python count
   that mirrors `sandwich231Triples` (positions `i < j < k`, `σ k` dominates `σ i`, `σ j` incomparable
   to both; Pareto dominance, identical points incomparable) equals `C(n,3) − Σ C(s_u, 2)` for
   `s = scores_brute`, equals `n231_brute`, and a pure-Python tournament has the out-degrees of
   `scores_brute`. For 3000 more cases it equals `certify(...)["n231"]`, `certified` is `n231 == 0`,
   and `broken` is `broken_brute`.
4. **The C++ kernel, `tests/cpp_kernel_check.py`** (seed 20231). CI builds
   `fbs_gyro/_lib/libfbs_domcount.so` from `fbs_gyro/fast/csrc/fbs_domcount.cpp` with the pipeline's
   own `make` rule (`g++ -O3 -std=c++17 -fPIC -fvisibility=hidden -shared`), which `lock_cert` loads
   with `ctypes`. It checks `count_le` (the exported `fbs_count_le`) against a numpy weak-dominance
   count on 1500 random rank matrices, and `tournament_scores`, `broken_locks` and `certify` against
   `scores_brute`, `broken_brute` and the formula on 3850 point sets (`n ≤ 12`, `13–70`, `71–400`; the
   kernel's recursive path needs more than 48 distinct points). Without a C++ compiler the tests are
   skipped, and CI sets `N231_REQUIRE=1` so a skip there is a failure.

The rest of the pipeline is not tested here.
