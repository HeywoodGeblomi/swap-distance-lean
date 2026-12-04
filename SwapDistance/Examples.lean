/-
L0 decide checks. The three smallest witnesses from the pipeline README
(PR #4 table, ψ = 9/10, score descending so `rs` is `0 .. n-1`, and `x = y`)
where `K*` and the layer-pair counts disagree.

`kStarOf` evaluates the definition `max(0, ⌈(Δ0 − Δ*)/2⌉)` with
`Δ* = max(⌊(1 − 9/10)·C(m, 2)⌋, Δ0 mod 2)` on the witness rows.
The minimum itself is Theorem A in `SwapDistance/KStar.lean`.
-/

module

public import SwapDistance.Basic

@[expose] public section

namespace SwapDistance

def countCmp (a : List ℕ) (cmp : ℕ → ℕ → Bool) : ℕ :=
  (List.range a.length).foldl (fun acc i =>
    acc + ((List.range a.length).filter fun j =>
      decide (i < j) && cmp (a.getD i 0) (a.getD j 0)).length) 0

def countUp (a : List ℕ) : ℕ :=
  countCmp a (fun u v => decide (u < v))

def countDown (a : List ℕ) : ℕ :=
  countCmp a (fun u v => decide (v < u))

def natAbsDiff (x y : ℕ) : ℕ :=
  (x - y) + (y - x)

/-- `K*` on one attribute list already written in `rs` order, at `ψ = 9/10`. -/
def kStarOf (a : List ℕ) : ℕ :=
  let d0 := natAbsDiff (countUp a) (countDown a)
  let raw := (a.length * (a.length - 1) / 2) / 10
  let dStar := max raw (d0 % 2)
  if dStar < d0 then (d0 - dStar + 1) / 2 else 0

/-- Attributes of the non-front rows `{ℓ > 1}`, kept in `rs` order. -/
def nonFrontAttrs (x layers : List ℕ) : List ℕ :=
  (x.zip layers).filterMap fun p => if 1 < p.2 then some p.1 else none

/-- `n = 4`, `x = y = (0,1,2,3)`, layers `1,2,3,4`. `K* = 1` and every layer count is `0`. -/
theorem L0_chain4 :
    (VFront (ofList [1, 2, 3, 4])).card = 0 ∧
    (V (ofList [1, 2, 3, 4])).card = 0 ∧
    (VLayersNonFront (ofList [1, 2, 3, 4])).card = 0 ∧
    (V (frontKey (ofList [1, 2, 3, 4]))).card = 0 ∧
    nonFrontAttrs [0, 1, 2, 3] [1, 2, 3, 4] = [1, 2, 3] ∧
    kStarOf [1, 2, 3] = 1 := by
  decide

/-- `n = 3`, `x = y = (0,2,1)`, layers `1,3,2`. `K* = 0` and the non-front layer count is `1`. -/
theorem L0_n3_out_of_layer :
    (VFront (ofList [1, 3, 2])).card = 0 ∧
    (V (ofList [1, 3, 2])).card = 1 ∧
    (VLayersNonFront (ofList [1, 3, 2])).card = 1 ∧
    (V (frontKey (ofList [1, 3, 2]))).card = 0 ∧
    nonFrontAttrs [0, 2, 1] [1, 3, 2] = [2, 1] ∧
    kStarOf [2, 1] = 0 := by
  decide

/-- `n = 2`, `x = y = (1,0)`, layers `2,1`. `K* = 0` and `|V_front| = |V_layers| = 1`. -/
theorem L0_n2_front :
    (VFront (ofList [2, 1])).card = 1 ∧
    (V (ofList [2, 1])).card = 1 ∧
    (VLayersNonFront (ofList [2, 1])).card = 0 ∧
    (V (frontKey (ofList [2, 1]))).card = 1 ∧
    nonFrontAttrs [1, 0] [2, 1] = [1] ∧
    kStarOf [1] = 0 := by
  decide

/-- The same paragraph's `n = 3` chain: all-rows `K* = 1`, non-front `K* = 0`. -/
theorem L0_chain3_two_kStar :
    kStarOf [0, 1, 2] = 1 ∧
    kStarOf (nonFrontAttrs [0, 1, 2] [1, 2, 3]) = 0 ∧
    (V (ofList [1, 2, 3])).card = 0 ∧
    (VFront (ofList [1, 2, 3])).card = 0 := by
  decide

end SwapDistance
