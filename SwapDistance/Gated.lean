/-
Gated vs. non-gated targets in the permutohedron.

`kdist σ τ` is the Kendall (adjacent-swap) distance between two rankings; `kendall p`
is the special case `kdist 1 p`. A ranking `π` lies *between* `σ` and `τ` when it keeps
every relative order on which `σ` and `τ` agree; this is exactly
`d(σ, τ) = d(σ, π) + d(π, τ)`.

* Theorem A. Every tier target `T_f` (so `T_front` and `T_layers`) is gated: the stable
  sort of `σ` by the block key `f` is the unique gate, and `d(σ, T_f)` is the number of
  cross-block pairs that `σ` inverts.
* Theorem B. The set `L(P)` of rankings that respect a set of locks is convex
  (geodesically closed), but not gated in general: the witness is `n = 3`,
  `P = {1 ≺ 2}`, `σ = 231`.
* Theorem C. For `σ ∈ L(P)`, both gates stay in `L(P)`, and every geodesic from `σ` to
  either gate stays in `L(P)`.
* Decomposition. `d(σ, T_layers) = BrokenLocks(σ) + BuryingInv(σ)`, and
  `BrokenLocks(σ) ≤ d(σ, L(P)) ≤ BrokenLocks(σ) + BuryingInv(σ)`.
-/

module

public import SwapDistance.Tier
public import SwapDistance.Attribute
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

/-! ### Kendall distance between two rankings -/

/-- Ordered pairs `(u, v)` that `σ` places `u` before `v` while `τ` places `v` before `u`.
Each unordered pair on which the two rankings disagree appears exactly once. -/
def disagree (σ τ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => σ.symm q.1 < σ.symm q.2 ∧ τ.symm q.2 < τ.symm q.1

/-- Kendall (swap) distance `d(σ, τ)` between two rankings. -/
def kdist (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  (disagree σ τ).card

@[simp] lemma mem_disagree {σ τ : Equiv.Perm (Fin n)} {u v : Fin n} :
    (u, v) ∈ disagree σ τ ↔ σ.symm u < σ.symm v ∧ τ.symm v < τ.symm u := by
  simp [disagree]

lemma symm_ne_of_lt {σ π : Equiv.Perm (Fin n)} {u v : Fin n} (h : σ.symm u < σ.symm v) :
    π.symm u ≠ π.symm v := by
  intro e
  have := π.symm.injective e
  subst this
  exact lt_irrefl _ h

/-- `kendall` is the distance from `rs`. -/
theorem kdist_one_left (p : Equiv.Perm (Fin n)) : kdist 1 p = kendall p := by
  unfold kdist kendall
  congr 1

lemma card_map_prodComm (s : Finset (Fin n × Fin n)) :
    (s.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding).card = s.card :=
  Finset.card_map _

theorem kdist_comm (σ τ : Equiv.Perm (Fin n)) : kdist σ τ = kdist τ σ := by
  unfold kdist
  rw [← card_map_prodComm (disagree σ τ)]
  congr 1
  ext ⟨u, v⟩
  simp [disagree, and_comm]

@[simp] theorem kdist_self (σ : Equiv.Perm (Fin n)) : kdist σ σ = 0 := by
  rw [kdist, Finset.card_eq_zero, disagree, Finset.filter_eq_empty_iff]
  intro q _ h
  exact lt_asymm h.1 h.2

theorem kdist_eq_zero_iff {σ τ : Equiv.Perm (Fin n)} : kdist σ τ = 0 ↔ σ = τ := by
  constructor
  · intro h
    have hE : ∀ u v, σ.symm u < σ.symm v → τ.symm u < τ.symm v := by
      intro u v huv
      by_contra hnot
      have hlt : τ.symm v < τ.symm u :=
        lt_of_le_of_ne (not_lt.mp hnot) (symm_ne_of_lt (π := τ) huv).symm
      have hmem : (u, v) ∈ disagree σ τ := mem_disagree.mpr ⟨huv, hlt⟩
      rw [kdist, Finset.card_eq_zero] at h
      simp [h] at hmem
    let ρ : Equiv.Perm (Fin n) := σ.trans τ.symm
    have hmono : Monotone ρ := by
      apply StrictMono.monotone
      intro i j hij
      have := hE (σ i) (σ j) (by simpa using hij)
      simpa [ρ] using this
    have hρ : ρ = 1 := (Equiv.Perm.monotone_iff ρ).1 hmono
    refine Equiv.ext fun x => ?_
    have := congrArg (fun e : Equiv.Perm (Fin n) => τ (e x)) hρ
    simpa [ρ] using this
  · rintro rfl
    exact kdist_self σ

lemma disagree_subset_union (σ π τ : Equiv.Perm (Fin n)) :
    disagree σ τ ⊆ disagree σ π ∪ disagree π τ := by
  rintro ⟨u, v⟩ h
  rw [mem_disagree] at h
  rw [Finset.mem_union, mem_disagree, mem_disagree]
  rcases lt_or_gt_of_ne (symm_ne_of_lt (π := π) h.1) with hp | hp
  · exact Or.inr ⟨hp, h.2⟩
  · exact Or.inl ⟨h.1, hp⟩

theorem kdist_triangle (σ π τ : Equiv.Perm (Fin n)) :
    kdist σ τ ≤ kdist σ π + kdist π τ :=
  (Finset.card_le_card (disagree_subset_union σ π τ)).trans (Finset.card_union_le _ _)

/-- `π` lies between `σ` and `τ`: it keeps every relative order on which they agree. -/
def Between (σ π τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v, σ.symm u < σ.symm v → τ.symm u < τ.symm v → π.symm u < π.symm v

theorem kdist_add_of_between {σ π τ : Equiv.Perm (Fin n)} (h : Between σ π τ) :
    kdist σ π + kdist π τ = kdist σ τ := by
  have hdis : Disjoint (disagree σ π) (disagree π τ) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    rw [mem_disagree] at h1 h2
    exact lt_asymm h1.2 h2.1
  have heq : disagree σ π ∪ disagree π τ = disagree σ τ := by
    apply Finset.Subset.antisymm _ (disagree_subset_union σ π τ)
    rintro ⟨u, v⟩ hq
    rw [Finset.mem_union, mem_disagree, mem_disagree] at hq
    rw [mem_disagree]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1, ?_⟩
      rcases lt_or_gt_of_ne (symm_ne_of_lt (π := τ) h1) with ht | ht
      · exact absurd (h u v h1 ht) (lt_asymm h2)
      · exact ht
    · refine ⟨?_, h2⟩
      rcases lt_or_gt_of_ne (symm_ne_of_lt (π := σ) h1) with hs | hs
      · exact hs
      · exact absurd (h v u hs h2) (lt_asymm h1)
  rw [kdist, kdist, kdist, ← heq, Finset.card_union_of_disjoint hdis]

theorem between_of_kdist_add {σ π τ : Equiv.Perm (Fin n)}
    (h : kdist σ π + kdist π τ = kdist σ τ) : Between σ π τ := by
  intro u v hs ht
  by_contra hp
  have hpl : π.symm v < π.symm u :=
    lt_of_le_of_ne (not_lt.mp hp) (symm_ne_of_lt (π := π) hs).symm
  have hmem : (u, v) ∈ disagree σ π ∪ disagree π τ :=
    Finset.mem_union_left _ (mem_disagree.mpr ⟨hs, hpl⟩)
  have hsub : disagree σ τ ⊆ (disagree σ π ∪ disagree π τ).erase (u, v) := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, disagree_subset_union σ π τ hq⟩
    rintro rfl
    exact lt_asymm ht (mem_disagree.mp hq).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have h2 := Finset.card_union_le (disagree σ π) (disagree π τ)
  have h3 : 0 < (disagree σ π ∪ disagree π τ).card := Finset.card_pos.mpr ⟨_, hmem⟩
  unfold kdist at h
  omega

/-- Betweenness is exactly additivity of the swap distance. -/
theorem between_iff_kdist_add {σ π τ : Equiv.Perm (Fin n)} :
    Between σ π τ ↔ kdist σ π + kdist π τ = kdist σ τ :=
  ⟨kdist_add_of_between, between_of_kdist_add⟩

/-! ### Swap paths between two rankings -/

lemma foldl_mul_left (σ p : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) :
    L.foldl (fun q k => q * adjSwap k) (σ * p) = σ * L.foldl (fun q k => q * adjSwap k) p := by
  induction L generalizing p with
  | nil => rfl
  | cons k L ih =>
    simp only [List.foldl_cons]
    rw [mul_assoc, ih]

lemma applyFrom_eq_mul (σ : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) :
    applyFrom σ L = σ * applySwaps L := by
  have := foldl_mul_left σ 1 L
  simpa [applyFrom, applySwaps] using this

lemma applyFrom_append (σ : Equiv.Perm (Fin n)) (L M : List (Fin (n - 1))) :
    applyFrom σ (L ++ M) = applyFrom (applyFrom σ L) M := by
  simp [applyFrom, List.foldl_append]

/-- `d(σ, τ) = d(rs, σ⁻¹ τ)`. -/
theorem kdist_eq_kendall (σ τ : Equiv.Perm (Fin n)) : kdist σ τ = kendall (σ⁻¹ * τ) := by
  have hs : ∀ x, (σ⁻¹ * τ).symm x = τ.symm (σ x) := fun x => rfl
  unfold kdist kendall
  apply Finset.card_nbij' (fun q => (σ.symm q.1, σ.symm q.2)) (fun q => (σ q.1, σ q.2))
  · rintro ⟨u, v⟩ h
    rw [Finset.mem_coe, mem_disagree] at h
    rw [Finset.mem_coe, mem_invSet, hs, hs]
    simpa using h
  · rintro ⟨i, j⟩ h
    rw [Finset.mem_coe, mem_invSet, hs, hs] at h
    rw [Finset.mem_coe, mem_disagree]
    simpa using h
  · rintro ⟨u, v⟩ _
    simp
  · rintro ⟨i, j⟩ _
    simp

/-- The adjacent-swap distance from `σ` to `τ` is `kdist σ τ`. -/
theorem kdist_swapDistance (σ τ : Equiv.Perm (Fin n)) :
    (∃ L : List (Fin (n - 1)), L.length = kdist σ τ ∧ applyFrom σ L = τ) ∧
      (∀ L : List (Fin (n - 1)), applyFrom σ L = τ → kdist σ τ ≤ L.length) := by
  constructor
  · obtain ⟨L, hL, hap⟩ := L3_exists_swapPath (σ⁻¹ * τ)
    refine ⟨L, by rw [hL, kdist_eq_kendall], ?_⟩
    rw [applyFrom_eq_mul, hap, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro L hL
    rw [kdist_eq_kendall, ← hL, applyFrom_eq_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    exact L2_swapPath_ge_kendall L

/-- A permutohedron geodesic: an adjacent-swap path from `σ` to `τ` of length `d(σ, τ)`. -/
def IsGeodesic (σ τ : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) : Prop :=
  applyFrom σ L = τ ∧ L.length = kdist σ τ

/-- Geodesics exist between any two rankings. -/
theorem exists_geodesic (σ τ : Equiv.Perm (Fin n)) : ∃ L, IsGeodesic σ τ L := by
  obtain ⟨L, hL, hap⟩ := (kdist_swapDistance σ τ).1
  exact ⟨L, hap, hL⟩

/-- Every vertex of a geodesic lies between its endpoints. -/
theorem between_of_geodesic {σ τ : Equiv.Perm (Fin n)} {L : List (Fin (n - 1))}
    (hL : IsGeodesic σ τ L) (k : ℕ) : Between σ (applyFrom σ (L.take k)) τ := by
  apply between_of_kdist_add
  have hsplit : applyFrom (applyFrom σ (L.take k)) (L.drop k) = τ := by
    rw [← applyFrom_append, List.take_append_drop]
    exact hL.1
  have h1 := (kdist_swapDistance σ (applyFrom σ (L.take k))).2 (L.take k) rfl
  have h2 := (kdist_swapDistance (applyFrom σ (L.take k)) τ).2 (L.drop k) hsplit
  have h3 := kdist_triangle σ (applyFrom σ (L.take k)) τ
  have h4 : (L.take k).length + (L.drop k).length = L.length := by
    rw [← List.length_append, List.take_append_drop]
  have h5 := hL.2
  omega

/-! ### Theorem A: tier targets are gated -/

/-- The gate of `σ` in `T_f`: stable sort of `σ` by the block key `f`. Blocks come in
increasing `f`; inside a block, `σ`'s relative order is kept. -/
def gate {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  σ * Tuple.sort (f ∘ σ)

lemma sort_symm_lt_iff {β : Type*} [LinearOrder β] (g : Fin n → β) (i j : Fin n) :
    (Tuple.sort g).symm i < (Tuple.sort g).symm j ↔ g i < g j ∨ (g i = g j ∧ i < j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := L5_sort_inverted_iff g hij
    have hne : (Tuple.sort g).symm i ≠ (Tuple.sort g).symm j :=
      fun e => hij.ne ((Tuple.sort g).symm.injective e)
    calc (Tuple.sort g).symm i < (Tuple.sort g).symm j
          ↔ ¬ (Tuple.sort g).symm j < (Tuple.sort g).symm i :=
            ⟨fun a => lt_asymm a, fun a => lt_of_le_of_ne (not_lt.mp a) hne⟩
      _ ↔ ¬ g j < g i := not_congr h
      _ ↔ g i < g j ∨ (g i = g j ∧ i < j) := by
        constructor
        · intro a
          rcases lt_or_eq_of_le (not_lt.mp a) with b | b
          · exact Or.inl b
          · exact Or.inr ⟨b, hij⟩
        · rintro (b | ⟨b, -⟩)
          · exact not_lt.mpr b.le
          · exact not_lt.mpr b.le
  · simp
  · have h := L5_sort_inverted_iff g hji
    rw [h]
    constructor
    · exact Or.inl
    · rintro (hg | ⟨-, hlt⟩)
      · exact hg
      · exact absurd hlt (lt_asymm hji)

lemma gate_symm_apply {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n))
    (u : Fin n) : (gate f σ).symm u = (Tuple.sort (f ∘ σ)).symm (σ.symm u) :=
  rfl

/-- Relative order in the gate: by block, ties broken by `σ`. -/
theorem gate_lt_iff {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n))
    (u v : Fin n) :
    (gate f σ).symm u < (gate f σ).symm v ↔
      f u < f v ∨ (f u = f v ∧ σ.symm u < σ.symm v) := by
  rw [gate_symm_apply, gate_symm_apply, sort_symm_lt_iff]
  simp

theorem gate_inTier {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    InTier f (gate f σ) :=
  Tuple.monotone_sort (f ∘ σ)

lemma InTier.le_of_lt {β : Type*} [LinearOrder β] {f : Fin n → β} {τ : Equiv.Perm (Fin n)}
    (h : InTier f τ) {u v : Fin n} (huv : τ.symm u < τ.symm v) : f u ≤ f v := by
  have := h huv.le
  simpa using this

theorem gate_between {β : Type*} [LinearOrder β] (f : Fin n → β) (σ τ : Equiv.Perm (Fin n))
    (hτ : InTier f τ) : Between σ (gate f σ) τ := by
  intro u v hs ht
  rw [gate_lt_iff]
  rcases lt_or_eq_of_le (hτ.le_of_lt ht) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hs⟩

/-- Cross-block pairs inverted by `σ`: `f u < f v` but `σ` places `v` before `u`. -/
def crossInv {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => f q.1 < f q.2 ∧ σ.symm q.2 < σ.symm q.1

theorem kdist_gate {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    kdist σ (gate f σ) = (crossInv f σ).card := by
  unfold kdist
  rw [← card_map_prodComm (crossInv f σ)]
  congr 1
  ext ⟨u, v⟩
  simp only [mem_disagree, gate_lt_iff, Finset.mem_map_equiv, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, crossInv, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hs, hf | ⟨-, hs'⟩⟩
    · exact ⟨hf, hs⟩
    · exact absurd hs' (lt_asymm hs)
  · rintro ⟨hf, hs⟩
    exact ⟨hs, Or.inl hf⟩

/-- **Theorem A** (tier targets are gated). For every block key `f` and every ranking `σ`,
the stable sort `gate f σ` lies in `T_f`, satisfies `d(σ, τ) = d(σ, π*) + d(π*, τ)` for
every `τ ∈ T_f`, is the only ranking in `T_f` with that property, and
`d(σ, T_f) = d(σ, π*)` is the number of cross-block pairs that `σ` inverts. -/
theorem A_tier_gated {β : Type*} [LinearOrder β] (f : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    InTier f (gate f σ) ∧
    (∀ τ, InTier f τ → kdist σ τ = kdist σ (gate f σ) + kdist (gate f σ) τ) ∧
    (∀ π, InTier f π → (∀ τ, InTier f τ → kdist σ τ = kdist σ π + kdist π τ) →
      π = gate f σ) ∧
    kdist σ (gate f σ) = (crossInv f σ).card ∧
    IsLeast {k | ∃ τ, InTier f τ ∧ kdist σ τ = k} (crossInv f σ).card := by
  have hadd : ∀ τ, InTier f τ → kdist σ τ = kdist σ (gate f σ) + kdist (gate f σ) τ :=
    fun τ hτ => (kdist_add_of_between (gate_between f σ τ hτ)).symm
  refine ⟨gate_inTier f σ, hadd, ?_, kdist_gate f σ, ?_⟩
  · intro π hπ h
    have h1 := h (gate f σ) (gate_inTier f σ)
    have h2 := hadd π hπ
    rw [kdist_comm (gate f σ) π] at h2
    have : kdist π (gate f σ) = 0 := by omega
    exact kdist_eq_zero_iff.mp this
  · refine ⟨⟨gate f σ, gate_inTier f σ, kdist_gate f σ⟩, ?_⟩
    rintro k ⟨τ, hτ, rfl⟩
    rw [hadd τ hτ, kdist_gate]
    exact Nat.le_add_right _ _

/-- Theorem A for `T_layers`. -/
theorem A_T_layers (ℓ : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    InTier ℓ (gate ℓ σ) ∧
    (∀ τ, InTier ℓ τ → kdist σ τ = kdist σ (gate ℓ σ) + kdist (gate ℓ σ) τ) ∧
    (∀ π, InTier ℓ π → (∀ τ, InTier ℓ τ → kdist σ τ = kdist σ π + kdist π τ) →
      π = gate ℓ σ) ∧
    kdist σ (gate ℓ σ) = (crossInv ℓ σ).card ∧
    IsLeast {k | ∃ τ, InTier ℓ τ ∧ kdist σ τ = k} (crossInv ℓ σ).card :=
  A_tier_gated ℓ σ

/-- Theorem A for `T_front` (front-first, key `[ℓ > 1]`). -/
theorem A_T_front (ℓ : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    InTier (frontKey ℓ) (gate (frontKey ℓ) σ) ∧
    (∀ τ, InTier (frontKey ℓ) τ →
      kdist σ τ = kdist σ (gate (frontKey ℓ) σ) + kdist (gate (frontKey ℓ) σ) τ) ∧
    (∀ π, InTier (frontKey ℓ) π →
      (∀ τ, InTier (frontKey ℓ) τ → kdist σ τ = kdist σ π + kdist π τ) →
      π = gate (frontKey ℓ) σ) ∧
    kdist σ (gate (frontKey ℓ) σ) = (crossInv (frontKey ℓ) σ).card ∧
    IsLeast {k | ∃ τ, InTier (frontKey ℓ) τ ∧ kdist σ τ = k} (crossInv (frontKey ℓ) σ).card :=
  A_tier_gated (frontKey ℓ) σ

/-- At `σ = rs` the gate is the repository's stable sort `Tuple.sort f`. -/
theorem gate_one {β : Type*} [LinearOrder β] (f : Fin n → β) :
    gate f 1 = Tuple.sort f := by
  simp [gate]

/-! ### Locks and linear extensions -/

section Locks

variable (lock : Fin n → Fin n → Prop)

/-- `L(P)`: rankings that respect every lock. `lock u v` (`u ≺_P v`) means `u` must be
ranked before `v`; for the dominance poset, `u` dominates `v`. No order axioms are needed. -/
def LinExt (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v, lock u v → p.symm u < p.symm v

/-- The layer function is compatible with the locks: `u ≺_P v` forces `ℓ u < ℓ v`.
Peel layers (layer `1` = the front, the elements nothing is locked before) satisfy this. -/
def LayerCompat (ℓ : Fin n → ℕ) : Prop :=
  ∀ u v, lock u v → ℓ u < ℓ v

instance [DecidableRel lock] (p : Equiv.Perm (Fin n)) : Decidable (LinExt lock p) := by
  unfold LinExt
  infer_instance

/-- Locks that `σ` breaks: `u ≺_P v` but `σ` places `v` before `u`. -/
def brokenLocks [DecidableRel lock] (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => lock q.1 q.2 ∧ σ.symm q.2 < σ.symm q.1

/-- Burying inversions: incomparable pairs with `ℓ u < ℓ v` that `σ` inverts. -/
def buryingInv [DecidableRel lock] (ℓ : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q =>
    ℓ q.1 < ℓ q.2 ∧ ¬ lock q.1 q.2 ∧ ¬ lock q.2 q.1 ∧ σ.symm q.2 < σ.symm q.1

variable {lock}

/-- Vertices between two linear extensions are linear extensions. -/
theorem linExt_of_between {σ ρ τ : Equiv.Perm (Fin n)} (hσ : LinExt lock σ)
    (hτ : LinExt lock τ) (h : Between σ ρ τ) : LinExt lock ρ :=
  fun u v huv => h u v (hσ u v huv) (hτ u v huv)

/-- **Theorem B, convexity.** `L(P)` is geodesically convex: if `σ, τ ∈ L(P)` and
`d(σ, ρ) + d(ρ, τ) = d(σ, τ)`, then `ρ ∈ L(P)`; in particular every vertex of every
geodesic from `σ` to `τ` lies in `L(P)`. -/
theorem B_linExt_convex {σ τ : Equiv.Perm (Fin n)} (hσ : LinExt lock σ)
    (hτ : LinExt lock τ) :
    (∀ ρ, kdist σ ρ + kdist ρ τ = kdist σ τ → LinExt lock ρ) ∧
    (∀ L, IsGeodesic σ τ L → ∀ k, LinExt lock (applyFrom σ (L.take k))) :=
  ⟨fun _ h => linExt_of_between hσ hτ (between_of_kdist_add h),
   fun _ hL k => linExt_of_between hσ hτ (between_of_geodesic hL k)⟩

/-- A gate for a block key that never puts a lock backwards keeps `σ`'s locks. -/
theorem gate_linExt {β : Type*} [LinearOrder β] {f : Fin n → β}
    (hf : ∀ u v, lock u v → f u ≤ f v) {σ : Equiv.Perm (Fin n)} (hσ : LinExt lock σ) :
    LinExt lock (gate f σ) := by
  intro u v huv
  rw [gate_lt_iff]
  rcases lt_or_eq_of_le (hf u v huv) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hσ u v huv⟩

/-- `T_layers ⊆ L(P)`. -/
theorem inTier_linExt {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ) {p : Equiv.Perm (Fin n)}
    (hp : InTier ℓ p) : LinExt lock p := by
  intro u v huv
  by_contra h
  have hlt : p.symm v < p.symm u :=
    lt_of_le_of_ne (not_lt.mp h)
      (fun e => (hℓ u v huv).ne (congrArg ℓ (p.symm.injective e).symm))
  exact absurd (hp.le_of_lt hlt) (not_le.mpr (hℓ u v huv))

lemma frontKey_le_of_lock {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ) :
    ∀ u v, lock u v → frontKey ℓ u ≤ frontKey ℓ v := by
  intro u v huv
  have := hℓ u v huv
  unfold frontKey
  split_ifs <;> omega

/-- **Theorem C** (lock-preserving retraction). If `σ ∈ L(P)`, then
`gate_front σ ∈ L(P) ∩ T_front` and `gate_layers σ ∈ T_layers ⊆ L(P)`, and every
geodesic from `σ` to either gate stays inside `L(P)` (no temporary lock breaks). -/
theorem C_lock_preserving_retraction {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ)
    {σ : Equiv.Perm (Fin n)} (hσ : LinExt lock σ) :
    (LinExt lock (gate (frontKey ℓ) σ) ∧ InTier (frontKey ℓ) (gate (frontKey ℓ) σ)) ∧
    (InTier ℓ (gate ℓ σ) ∧ ∀ p, InTier ℓ p → LinExt lock p) ∧
    (∀ L, IsGeodesic σ (gate (frontKey ℓ) σ) L → ∀ k, LinExt lock (applyFrom σ (L.take k))) ∧
    (∀ L, IsGeodesic σ (gate ℓ σ) L → ∀ k, LinExt lock (applyFrom σ (L.take k))) := by
  have hF : LinExt lock (gate (frontKey ℓ) σ) := gate_linExt (frontKey_le_of_lock hℓ) hσ
  have hL : LinExt lock (gate ℓ σ) := inTier_linExt hℓ (gate_inTier ℓ σ)
  exact ⟨⟨hF, gate_inTier _ σ⟩, ⟨gate_inTier ℓ σ, fun p hp => inTier_linExt hℓ hp⟩,
    (B_linExt_convex hσ hF).2, (B_linExt_convex hσ hL).2⟩

variable [DecidableRel lock]

theorem crossInv_card_decomp {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ)
    (σ : Equiv.Perm (Fin n)) :
    (crossInv ℓ σ).card = (brokenLocks lock σ).card + (buryingInv lock ℓ σ).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun q => lock q.1 q.2)]
  congr 2
  · ext ⟨u, v⟩
    simp only [crossInv, brokenLocks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h⟩, hl⟩
      exact ⟨hl, h⟩
    · rintro ⟨hl, h⟩
      exact ⟨⟨hℓ u v hl, h⟩, hl⟩
  · ext ⟨u, v⟩
    simp only [crossInv, buryingInv, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3, fun h => absurd (hℓ v u h) (lt_asymm h1), h2⟩
    · rintro ⟨h1, h3, -, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩

/-- **Decomposition.** `d(σ, T_layers) = BrokenLocks(σ) + BuryingInv(σ)`, attained by the
layer gate. -/
theorem layer_distance_decomp {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ)
    (σ : Equiv.Perm (Fin n)) :
    kdist σ (gate ℓ σ) = (brokenLocks lock σ).card + (buryingInv lock ℓ σ).card ∧
    IsLeast {k | ∃ τ, InTier ℓ τ ∧ kdist σ τ = k}
      ((brokenLocks lock σ).card + (buryingInv lock ℓ σ).card) := by
  rw [← crossInv_card_decomp hℓ σ]
  exact ⟨kdist_gate ℓ σ, (A_tier_gated ℓ σ).2.2.2.2⟩

/-- Every ranking in `L(P)` is at least `BrokenLocks(σ)` away from `σ`. -/
theorem brokenLocks_le_kdist (σ : Equiv.Perm (Fin n)) {τ : Equiv.Perm (Fin n)}
    (hτ : LinExt lock τ) : (brokenLocks lock σ).card ≤ kdist σ τ := by
  rw [← card_map_prodComm (brokenLocks lock σ)]
  apply Finset.card_le_card
  rintro ⟨u, v⟩ hq
  simp only [brokenLocks, Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact mem_disagree.mpr ⟨hq.2, hτ v u hq.1⟩

/-- **Sandwich.** `BrokenLocks(σ) ≤ d(σ, L(P)) ≤ BrokenLocks(σ) + BuryingInv(σ)`, where
`d(σ, L(P))` is the least distance from `σ` to a linear extension (which exists). -/
theorem LP_distance_sandwich {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ)
    (σ : Equiv.Perm (Fin n)) :
    (∀ τ, LinExt lock τ → (brokenLocks lock σ).card ≤ kdist σ τ) ∧
    (LinExt lock (gate ℓ σ) ∧
      kdist σ (gate ℓ σ) = (brokenLocks lock σ).card + (buryingInv lock ℓ σ).card) ∧
    ∃ m, IsLeast {k | ∃ τ, LinExt lock τ ∧ kdist σ τ = k} m ∧
      (brokenLocks lock σ).card ≤ m ∧
      m ≤ (brokenLocks lock σ).card + (buryingInv lock ℓ σ).card := by
  have hG : LinExt lock (gate ℓ σ) := inTier_linExt hℓ (gate_inTier ℓ σ)
  have hD := (layer_distance_decomp hℓ σ).1
  refine ⟨fun τ hτ => brokenLocks_le_kdist σ hτ, ⟨hG, hD⟩, ?_⟩
  classical
  have hne : ∃ k, ∃ τ, LinExt lock τ ∧ kdist σ τ = k := ⟨_, gate ℓ σ, hG, rfl⟩
  refine ⟨Nat.find hne, ⟨Nat.find_spec hne, fun k hk => Nat.find_min' hne hk⟩, ?_, ?_⟩
  · obtain ⟨τ, hτ, hk⟩ := Nat.find_spec hne
    rw [← hk]
    exact brokenLocks_le_kdist σ hτ
  · exact Nat.find_min' hne ⟨gate ℓ σ, hG, hD⟩

/-- For a lock-preserving ranking, `d(σ, T_layers) = BuryingInv(σ)`. -/
theorem layer_distance_of_lock_preserving {ℓ : Fin n → ℕ} (hℓ : LayerCompat lock ℓ)
    {σ : Equiv.Perm (Fin n)} (hσ : LinExt lock σ) :
    kdist σ (gate ℓ σ) = (buryingInv lock ℓ σ).card := by
  have hb : brokenLocks lock σ = ∅ := by
    rw [brokenLocks, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨hl, h⟩
    exact lt_asymm h (hσ u v hl)
  rw [(layer_distance_decomp hℓ σ).1, hb, Finset.card_empty, zero_add]

end Locks

/-! ### Theorem B: `L(P)` is not gated -/

/-- `P = {1 ≺ 2}` on three items, written 0-indexed: item `0` before item `1`. -/
def lockB (u v : Fin 3) : Prop := u = 0 ∧ v = 1

instance : DecidableRel lockB := fun u v => by
  unfold lockB
  infer_instance

/-- `σ = 231` (one-line, 1-indexed): positions hold items `1, 2, 0` (0-indexed). -/
def σB : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- `312`. -/
def p312 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- `132`. -/
def p132 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

/-- **Theorem B, witness.** For `P = {1 ≺ 2}` and `σ = 231`, the linear extensions `123`
and `312` are both at distance `2` (the minimum over `L(P)`), `132` is at distance `3`,
and no linear extension is a gate for `σ`. -/
theorem B_LP_not_gated :
    LinExt lockB (1 : Equiv.Perm (Fin 3)) ∧ LinExt lockB p312 ∧ LinExt lockB p132 ∧
    kdist σB 1 = 2 ∧ kdist σB p312 = 2 ∧ kdist σB p132 = 3 ∧
    (1 : Equiv.Perm (Fin 3)) ≠ p312 ∧
    IsLeast {k | ∃ τ, LinExt lockB τ ∧ kdist σB τ = k} 2 ∧
    (∀ τ, LinExt lockB τ → kdist σB τ = 2 → τ = 1 ∨ τ = p312) ∧
    ¬ ∃ π, LinExt lockB π ∧ ∀ τ, LinExt lockB τ → kdist σB τ = kdist σB π + kdist π τ := by
  have hall : ∀ τ : Equiv.Perm (Fin 3), LinExt lockB τ →
      2 ≤ kdist σB τ ∧ (kdist σB τ = 2 → τ = 1 ∨ τ = p312) := by
    decide
  have h1 : LinExt lockB (1 : Equiv.Perm (Fin 3)) := by decide
  have h2 : LinExt lockB p312 := by decide
  have d1 : kdist σB 1 = 2 := by decide
  have d2 : kdist σB p312 = 2 := by decide
  have d12 : kdist (1 : Equiv.Perm (Fin 3)) p312 = 2 := by decide
  refine ⟨h1, h2, by decide, d1, d2, by decide, by decide,
    ⟨⟨1, h1, d1⟩, ?_⟩, fun τ hτ => (hall τ hτ).2, ?_⟩
  · rintro k ⟨τ, hτ, rfl⟩
    exact (hall τ hτ).1
  · rintro ⟨π, hπ, h⟩
    have e1 := h 1 h1
    have e2 := h p312 h2
    have t := kdist_triangle 1 π p312
    have c := kdist_comm (1 : Equiv.Perm (Fin 3)) π
    have m := (hall π hπ).1
    omega

end SwapDistance
