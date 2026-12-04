/-
Milestone 1 definitions for the tier-distance theorem.

Rankings are permutations of `Fin n` in one-line notation: the item in position `i`
is `p i`. The reference ranking `rs` is the identity, so `i < j` means `rs` places
`i` before `j`. An inversion is a pair that a ranking places in the opposite order.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

/-- Position `k` in a ranking of `Fin n`, for an adjacent swap with `k + 1`. -/
def lo (k : Fin (n - 1)) : Fin n :=
  ⟨k.val, by have hk := k.isLt; omega⟩

/-- The position immediately after `lo k`. -/
def hi (k : Fin (n - 1)) : Fin n :=
  ⟨k.val + 1, by have hk := k.isLt; omega⟩

@[simp] lemma lo_val (k : Fin (n - 1)) : (lo k).val = k.val := rfl

@[simp] lemma hi_val (k : Fin (n - 1)) : (hi k).val = k.val + 1 := rfl

lemma lo_lt_hi (k : Fin (n - 1)) : lo k < hi k := by
  simp [Fin.lt_def, lo_val, hi_val]

lemma lo_ne_hi (k : Fin (n - 1)) : lo k ≠ hi k :=
  (lo_lt_hi k).ne

/-- Exchange the entries in positions `k` and `k + 1`. -/
def adjSwap (k : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (lo k) (hi k)

/-- Inversions of a ranking against `rs`: pairs `i < j` with `j` before `i`. -/
def invSet (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ p.symm q.2 < p.symm q.1

@[simp] lemma mem_invSet {p : Equiv.Perm (Fin n)} {i j : Fin n} :
    (i, j) ∈ invSet p ↔ i < j ∧ p.symm j < p.symm i := by
  simp [invSet]

/-- Kendall distance `d(p) = |Inv(p)|` from `rs` to `p`. -/
def kendall (p : Equiv.Perm (Fin n)) : ℕ :=
  (invSet p).card

/-- Out-of-tier pairs: `i < j` and `f i > f j`. -/
def V {β : Type*} [LinearOrder β] (f : Fin n → β) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ f q.2 < f q.1

@[simp] lemma mem_V {β : Type*} [LinearOrder β] {f : Fin n → β} {i j : Fin n} :
    (i, j) ∈ V f ↔ i < j ∧ f j < f i := by
  simp [V]

/-- `p` lies in `T_f` when `f` is monotone along `p` (non-decreasing in position). -/
def InTier {β : Type*} [Preorder β] (f : Fin n → β) (p : Equiv.Perm (Fin n)) : Prop :=
  Monotone (f ∘ p)

/-- Tier key for `T_front`: `0` on `{ℓ ≤ 1}` and `1` on `{ℓ > 1}`.
This is the plan's `f = [ℓ > 1]`. -/
def frontKey (ℓ : Fin n → ℕ) : Fin n → ℕ :=
  fun i => if 1 < ℓ i then 1 else 0

/-- README shape of `V_front`: `rs` places a layer `> 1` before a layer `1`. -/
def VFront (ℓ : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ 1 < ℓ q.1 ∧ ℓ q.2 = 1

/-- Out-of-layer pairs inside the non-front block `{ℓ > 1}`. -/
def VLayersNonFront (ℓ : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q =>
    q.1 < q.2 ∧ 1 < ℓ q.1 ∧ 1 < ℓ q.2 ∧ ℓ q.2 < ℓ q.1

/-- Read a list as a tier (or attribute) function on `Fin` of that length. -/
def ofList (a : List ℕ) : Fin a.length → ℕ :=
  fun i => a.get i

end SwapDistance
