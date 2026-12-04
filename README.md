# swap-distance-lean

Lean 4 formalization of the tier-distance half of the swap-distance theorem from
[HeywoodGeblomi/fbs-gyro-pipeline](https://github.com/HeywoodGeblomi/fbs-gyro-pipeline).

The pipeline states the result in the README section "Min-swap line and the two targets"
(PR [#3](https://github.com/HeywoodGeblomi/fbs-gyro-pipeline/pull/3), merge `2c48980`).
This repository is milestone 1 of the formalization plan: lemmas L0–L6 only.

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
entries in positions `k` and `k + 1`.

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

## Scope

Milestone 1 only. The statements are the plan's L0–L6, including the Kendall lemma
that the adjacent-swap distance from `rs` to a single ranking `p` equals `d(p)`.

Not in this milestone:

- **K\*** (plan L7–L13): `⌈(Δ0 − Δ*)/2⌉` as the minimum distance to the fairness
  threshold, including attribute ties. The pipeline cites this from the Fair Bubble
  Sort paper and does not prove it on `main`. Open PR
  [#4](https://github.com/HeywoodGeblomi/fbs-gyro-pipeline/pull/4) records an informal
  argument. This repository only evaluates the formula on the four small witnesses
  below. It does not prove that the value is a minimum.
- **Composition** (plan L14–L15): machine distance `|V_front| + K*` on `T_M`.
- **L16**, the concrete Python loop, is out of scope.

`K*` is not identified with `|V_front|` or `|V_layers|`. The decide checks are the
three smallest witnesses from the PR #4 table (`ψ = 9/10`, `rs` the identity, `x = y`),
plus the `n = 3` chain's all-rows versus non-front split:

| case | `K*` | `\|V_front\|` | `\|V_layers\|` | `\|V_layers\|` on non-front |
|---|---:|---:|---:|---:|
| `n = 4`, layers `1,2,3,4` | 1 | 0 | 0 | 0 |
| `n = 3`, layers `1,3,2` | 0 | 0 | 1 | 1 |
| `n = 2`, layers `2,1` | 0 | 1 | 1 | 0 |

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

No lemma in this milestone is left open.

## Build

Toolchain `leanprover/lean4:v4.35.0`, the same pin as
[proof-distance-lean](https://github.com/HeywoodGeblomi/proof-distance-lean).
Mathlib is the tag `v4.35.0`, whose own `lean-toolchain` is `v4.35.0`.

```bash
lake exe cache get
lake build
```

CI builds the project and rejects an unfinished proof in `SwapDistance.lean` or
`SwapDistance/`.
