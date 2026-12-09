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
* 231 characterization and minimality. For strict partial orders, `d(σ, L(P)) > BrokenLocks(σ)`
  iff `σ` has a 231 sandwich, and the sandwich is the unique inclusion-minimal obstruction:
  none on at most two items, exactly the single-lock pattern `(v, w, u)` on three, and none
  after deleting a position of a sandwich.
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

/-! ### The 231 characterization of a positive lock-repair tax

`Δtax(σ) = d(σ, L(P)) - BrokenLocks(σ)`. For a strict partial order of locks,
`Δtax(σ) > 0` exactly when `σ` contains a 231 sandwich: positions `i < j < k` with
`σ k ≺ σ i` and `σ j` incomparable to both. The sandwich direction needs no hypothesis
on the locks. For the converse, the repaired order `repairRel` (σ's order with every
broken lock flipped) is a strict total order when there is no sandwich, and its
ranking differs from `σ` on exactly the broken locks. -/

/-- A 231 sandwich: positions `i < j < k` with `σ k ≺ σ i`, and `σ j` incomparable to
both `σ i` and `σ k`. -/
def Sandwich231 (lock : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ lock (σ k) (σ i) ∧
    ¬ lock (σ i) (σ j) ∧ ¬ lock (σ j) (σ i) ∧ ¬ lock (σ j) (σ k) ∧ ¬ lock (σ k) (σ j)

/-- `σ`'s order with every broken lock repaired: `x` comes before `y` when `σ` puts `x`
first and `y ≺ x` fails, or `σ` puts `y` first but `x ≺ y`. -/
def repairRel (lock : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  (σ.symm x < σ.symm y ∧ ¬ lock y x) ∨ (σ.symm y < σ.symm x ∧ lock x y)

instance (lock : Fin n → Fin n → Prop) [DecidableRel lock] (σ : Equiv.Perm (Fin n)) :
    DecidableRel (repairRel lock σ) := fun x y => by
  unfold repairRel
  infer_instance

section Tax

variable {lock : Fin n → Fin n → Prop} [DecidableRel lock]

lemma broken_map_subset_disagree (σ : Equiv.Perm (Fin n)) {τ : Equiv.Perm (Fin n)}
    (hτ : LinExt lock τ) :
    (brokenLocks lock σ).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding ⊆ disagree σ τ := by
  rintro ⟨u, v⟩ hq
  simp only [brokenLocks, Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact mem_disagree.mpr ⟨hq.2, hτ v u hq.1⟩

lemma mem_broken_map {σ : Equiv.Perm (Fin n)} {u v : Fin n} :
    (u, v) ∈ (brokenLocks lock σ).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding ↔
      lock v u ∧ σ.symm u < σ.symm v := by
  simp [brokenLocks]

/-- A 231 sandwich forces a positive tax: every linear extension is strictly more than
`BrokenLocks(σ)` away from `σ`. No hypothesis on the locks is needed. -/
theorem tax_pos_of_sandwich231 {σ : Equiv.Perm (Fin n)} (hs : Sandwich231 lock σ)
    {τ : Equiv.Perm (Fin n)} (hτ : LinExt lock τ) :
    (brokenLocks lock σ).card < kdist σ τ := by
  obtain ⟨i, j, k, hij, hjk, hca, -, hba, -, hcb⟩ := hs
  have hsub := broken_map_subset_disagree σ hτ
  have hne : τ.symm (σ i) ≠ τ.symm (σ j) := fun e => hij.ne (σ.injective (τ.symm.injective e))
  have hτca := hτ _ _ hca
  obtain ⟨q, hq, hqn⟩ : ∃ q ∈ disagree σ τ,
      q ∉ (brokenLocks lock σ).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(σ j, σ k), ?_, ?_⟩
      · rw [mem_disagree]
        simpa using ⟨hjk, hτca.trans h⟩
      · rw [mem_broken_map]
        exact fun h' => hcb h'.1
    · refine ⟨(σ i, σ j), ?_, ?_⟩
      · rw [mem_disagree]
        simpa using ⟨hij, h⟩
      · rw [mem_broken_map]
        exact fun h' => hba h'.1
  rw [← card_map_prodComm (brokenLocks lock σ), kdist]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨q, hq, hqn⟩)

omit [DecidableRel lock] in
lemma repairRel_irrefl (σ : Equiv.Perm (Fin n)) (x : Fin n) : ¬ repairRel lock σ x x := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact lt_irrefl _ h

lemma repairRel_total (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hxy : x ≠ y) :
    repairRel lock σ x y ∨ repairRel lock σ y x := by
  unfold repairRel
  rcases lt_or_gt_of_ne (fun e => hxy (σ.symm.injective e)) with h | h
  · by_cases hl : lock y x
    · exact Or.inr (Or.inr ⟨h, hl⟩)
    · exact Or.inl (Or.inl ⟨h, hl⟩)
  · by_cases hl : lock x y
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl ⟨h, hl⟩)

lemma no_sandwich_items {σ : Equiv.Perm (Fin n)} (hns : ¬ Sandwich231 lock σ) :
    ∀ a b c, σ.symm a < σ.symm b → σ.symm b < σ.symm c → lock c a →
      lock a b ∨ lock b a ∨ lock b c ∨ lock c b := by
  intro a b c hab hbc hca
  by_contra h
  simp only [not_or] at h
  exact hns ⟨σ.symm a, σ.symm b, σ.symm c, hab, hbc, by simpa using hca,
    by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1, by simpa using h.2.2.2⟩

omit [DecidableRel lock] in
lemma repairRel_trans (htrans : ∀ u v w, lock u v → lock v w → lock u w)
    {σ : Equiv.Perm (Fin n)}
    (hS : ∀ a b c, σ.symm a < σ.symm b → σ.symm b < σ.symm c → lock c a →
      lock a b ∨ lock b a ∨ lock b c ∨ lock c b)
    {x y z : Fin n} (h1 : repairRel lock σ x y) (h2 : repairRel lock σ y z) :
    repairRel lock σ x z := by
  unfold repairRel at *
  rcases h1 with ⟨hxy, nyx⟩ | ⟨hyx, lxy⟩ <;> rcases h2 with ⟨hyz, nzy⟩ | ⟨hzy, lyz⟩
  · refine Or.inl ⟨hxy.trans hyz, fun lzx => ?_⟩
    rcases hS x y z hxy hyz lzx with h | h | h | h
    · exact nzy (htrans _ _ _ lzx h)
    · exact nyx h
    · exact nyx (htrans _ _ _ h lzx)
    · exact nzy h
  · rcases lt_trichotomy (σ.symm x) (σ.symm z) with hxz | hxz | hxz
    · exact Or.inl ⟨hxz, fun lzx => nyx (htrans _ _ _ lyz lzx)⟩
    · have := σ.symm.injective hxz
      subst this
      exact absurd lyz nyx
    · refine Or.inr ⟨hxz, ?_⟩
      rcases hS z x y hxz hxy lyz with h | h | h | h
      · exact absurd (htrans _ _ _ lyz h) nyx
      · exact h
      · exact htrans _ _ _ h lyz
      · exact absurd h nyx
  · rcases lt_trichotomy (σ.symm x) (σ.symm z) with hxz | hxz | hxz
    · exact Or.inl ⟨hxz, fun lzx => nzy (htrans _ _ _ lzx lxy)⟩
    · have := σ.symm.injective hxz
      subst this
      exact absurd lxy nzy
    · refine Or.inr ⟨hxz, ?_⟩
      rcases hS y z x hyz hxz lxy with h | h | h | h
      · exact htrans _ _ _ lxy h
      · exact absurd h nzy
      · exact absurd (htrans _ _ _ h lxy) nzy
      · exact h
  · exact Or.inr ⟨hzy.trans hyx, htrans _ _ _ lxy lyz⟩

variable (lock) in
/-- Position of `x` in the repaired order: the number of items repaired ahead of it. -/
def repairRank (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun y => repairRel lock σ y x).card, by
    have h : (Finset.univ.filter fun y => repairRel lock σ y x).card <
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, Finset.mem_univ _, repairRel_irrefl (lock := lock) σ x⟩)
    simpa using h⟩

lemma repairRank_lt_iff (htrans : ∀ u v w, lock u v → lock v w → lock u w)
    {σ : Equiv.Perm (Fin n)} (hns : ¬ Sandwich231 lock σ) (x y : Fin n) :
    repairRank lock σ x < repairRank lock σ y ↔ repairRel lock σ x y := by
  have hS := no_sandwich_items hns
  have key : ∀ a b, repairRel lock σ a b → repairRank lock σ a < repairRank lock σ b := by
    intro a b hab
    rw [Fin.lt_def]
    show (Finset.univ.filter fun y => repairRel lock σ y a).card <
      (Finset.univ.filter fun y => repairRel lock σ y b).card
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨a, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact repairRel_trans htrans hS hz hab
    · simpa using hab
    · simpa using repairRel_irrefl (lock := lock) σ a
  refine ⟨fun h => ?_, key x y⟩
  by_cases hxy : x = y
  · subst hxy
    exact absurd h (lt_irrefl _)
  · rcases repairRel_total (lock := lock) σ hxy with h' | h'
    · exact h'
    · exact absurd (key y x h') (lt_asymm h)

lemma repairRank_injective (htrans : ∀ u v w, lock u v → lock v w → lock u w)
    {σ : Equiv.Perm (Fin n)} (hns : ¬ Sandwich231 lock σ) :
    Function.Injective (repairRank lock σ) := by
  intro x y e
  by_contra hxy
  rcases repairRel_total (lock := lock) σ hxy with h | h
  · exact (lt_irrefl (repairRank lock σ y)) (e ▸ (repairRank_lt_iff htrans hns x y).2 h)
  · exact (lt_irrefl (repairRank lock σ x)) (e ▸ (repairRank_lt_iff htrans hns y x).2 h)

/-- No 231 sandwich gives zero tax: some linear extension is exactly `BrokenLocks(σ)` away.
Needs the locks to be a strict partial order (irreflexive and transitive). -/
theorem tax_zero_of_no_sandwich231 (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w)
    {σ : Equiv.Perm (Fin n)} (hns : ¬ Sandwich231 lock σ) :
    ∃ τ, LinExt lock τ ∧ kdist σ τ = (brokenLocks lock σ).card := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective (repairRank lock σ)
    (Finite.injective_iff_bijective.mp (repairRank_injective htrans hns))
  have hτ : ∀ x y, e.symm.symm x < e.symm.symm y ↔ repairRel lock σ x y := by
    intro x y
    simpa [e] using repairRank_lt_iff htrans hns x y
  refine ⟨e.symm, ?_, ?_⟩
  · intro u v huv
    rw [hτ]
    have huv' : u ≠ v := fun h => hirr u (h ▸ huv)
    rcases lt_or_gt_of_ne (fun h => huv' (σ.symm.injective h)) with h | h
    · exact Or.inl ⟨h, fun hvu => hirr u (htrans _ _ _ huv hvu)⟩
    · exact Or.inr ⟨h, huv⟩
  · rw [kdist, ← card_map_prodComm (brokenLocks lock σ)]
    congr 1
    ext ⟨u, v⟩
    rw [mem_disagree, mem_broken_map, hτ]
    unfold repairRel
    constructor
    · rintro ⟨h, ⟨h', -⟩ | ⟨-, hl⟩⟩
      · exact absurd h' (lt_asymm h)
      · exact ⟨hl, h⟩
    · rintro ⟨hl, h⟩
      exact ⟨h, Or.inr ⟨h, hl⟩⟩

/-- **231 characterization.** For a strict partial order of locks, every linear
extension is strictly more than `BrokenLocks(σ)` away from `σ` (positive tax) if and only
if `σ` contains a 231 sandwich. -/
theorem tax_pos_iff_sandwich231 (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    (∀ τ, LinExt lock τ → (brokenLocks lock σ).card < kdist σ τ) ↔ Sandwich231 lock σ := by
  constructor
  · intro h
    by_contra hns
    obtain ⟨τ, hτ, hk⟩ := tax_zero_of_no_sandwich231 hirr htrans hns
    exact absurd (h τ hτ) (by omega)
  · intro hs τ hτ
    exact tax_pos_of_sandwich231 hs hτ

/-- **231 characterization, distance form.** If `m = d(σ, L(P))` (the least distance from
`σ` to a linear extension), then `BrokenLocks(σ) < m` iff `σ` contains a 231 sandwich, and
`m = BrokenLocks(σ)` otherwise. -/
theorem LP_distance_gt_broken_iff_sandwich231 (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (hm : IsLeast {k | ∃ τ, LinExt lock τ ∧ kdist σ τ = k} m) :
    ((brokenLocks lock σ).card < m ↔ Sandwich231 lock σ) ∧
    (¬ Sandwich231 lock σ → m = (brokenLocks lock σ).card) := by
  obtain ⟨⟨τ0, hτ0, rfl⟩, hmin⟩ := hm
  have hzero : ¬ Sandwich231 lock σ → kdist σ τ0 = (brokenLocks lock σ).card := by
    intro hns
    obtain ⟨τ, hτ, hk⟩ := tax_zero_of_no_sandwich231 hirr htrans hns
    have h1 := hmin ⟨τ, hτ, hk⟩
    have h2 := brokenLocks_le_kdist σ hτ0
    omega
  refine ⟨⟨fun h => ?_, fun hs => tax_pos_of_sandwich231 hs hτ0⟩, hzero⟩
  by_contra hns
  have := hzero hns
  omega

end Tax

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

/-- The Theorem B witness is the canonical 231 sandwich (positions `0 < 1 < 2`). -/
theorem B_witness_sandwich231 : Sandwich231 lockB σB :=
  ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Minimality of the 231 obstruction

Together with `tax_pos_iff_sandwich231`, the 3-element 231 sandwich is the unique
inclusion-minimal obstruction to zero tax: no instance on at most two items has positive tax,
on three items positive tax happens exactly at `σ = (v, w, u)` (one-line) for a single lock
`u ≺ v` with `w` incomparable to both, and restricting a sandwich to a proper subset of its
three positions leaves zero tax. -/

section Minimal

variable {lock : Fin n → Fin n → Prop} [DecidableRel lock]

/-- A 231 sandwich needs three distinct positions, so there is none on at most two items. -/
theorem not_sandwich231_of_le_two (hn : n ≤ 2) (lock : Fin n → Fin n → Prop)
    (σ : Equiv.Perm (Fin n)) : ¬ Sandwich231 lock σ := by
  rintro ⟨i, j, k, hij, hjk, -⟩
  have := k.isLt
  have : (i : ℕ) < j := hij
  have : (j : ℕ) < k := hjk
  omega

/-- **No smaller obstruction.** On at most two items, every strict partial order of locks
has zero tax at every `σ`: some linear extension is exactly `BrokenLocks(σ)` away. -/
theorem tax_zero_of_le_two (hn : n ≤ 2) (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    ∃ τ, LinExt lock τ ∧ kdist σ τ = (brokenLocks lock σ).card :=
  tax_zero_of_no_sandwich231 hirr htrans (not_sandwich231_of_le_two hn lock σ)

/-- **No smaller obstruction, distance form.** On at most two items,
`d(σ, L(P)) = BrokenLocks(σ)`. -/
theorem LP_distance_eq_broken_of_le_two (hn : n ≤ 2) (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (hm : IsLeast {k | ∃ τ, LinExt lock τ ∧ kdist σ τ = k} m) :
    m = (brokenLocks lock σ).card :=
  (LP_distance_gt_broken_iff_sandwich231 hirr htrans σ hm).2
    (not_sandwich231_of_le_two hn lock σ)

/-- On three items a 231 sandwich sits at positions `0 < 1 < 2`: it is a lock `u ≺ v` with
`w` incomparable to both and `σ = (v, w, u)` in one-line form. -/
theorem sandwich231_fin3_iff (lock : Fin 3 → Fin 3 → Prop) (σ : Equiv.Perm (Fin 3)) :
    Sandwich231 lock σ ↔ ∃ u v w : Fin 3, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ lock u v ∧
      ¬ lock u w ∧ ¬ lock w u ∧ ¬ lock v w ∧ ¬ lock w v ∧
      σ 0 = v ∧ σ 1 = w ∧ σ 2 = u := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hki, hij', hji, hjk', hkj⟩
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    subst hi hj hk
    refine ⟨σ 2, σ 0, σ 1, ?_, ?_, ?_, hki, hkj, hjk', hij', hji, rfl, rfl, rfl⟩ <;>
      exact fun e => absurd (σ.injective e) (by decide)
  · rintro ⟨u, v, w, -, -, -, huv, huw, hwu, hvw, hwv, h0, h1, h2⟩
    exact ⟨0, 1, 2, by decide, by decide, h2 ▸ h0 ▸ huv, h0 ▸ h1 ▸ hvw, h1 ▸ h0 ▸ hwv,
      h1 ▸ h2 ▸ hwu, h2 ▸ h1 ▸ huw⟩

/-- **Unique `n = 3` obstruction, every order.** For a strict partial order of locks on
three items, `σ` has positive tax iff `σ = (v, w, u)` in one-line form for a lock `u ≺ v`
and a `w` incomparable to both. -/
theorem tax_pos_fin3_iff {lock : Fin 3 → Fin 3 → Prop} [DecidableRel lock]
    (hirr : ∀ u, ¬ lock u u) (htrans : ∀ u v w, lock u v → lock v w → lock u w)
    (σ : Equiv.Perm (Fin 3)) :
    (∀ τ, LinExt lock τ → (brokenLocks lock σ).card < kdist σ τ) ↔
      ∃ u v w : Fin 3, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ lock u v ∧
        ¬ lock u w ∧ ¬ lock w u ∧ ¬ lock v w ∧ ¬ lock w v ∧
        σ 0 = v ∧ σ 1 = w ∧ σ 2 = u := by
  rw [tax_pos_iff_sandwich231 hirr htrans, sandwich231_fin3_iff]

/-- **Which orders on three items have an obstruction.** A strict partial order of locks on
three items has positive tax at some `σ` iff it has exactly one lock. In particular chains
(three locks), orders with two locks, and the empty order have zero tax on all of `S_3`. -/
theorem exists_tax_pos_fin3_iff {lock : Fin 3 → Fin 3 → Prop} [DecidableRel lock]
    (hirr : ∀ u, ¬ lock u u) (htrans : ∀ u v w, lock u v → lock v w → lock u w) :
    (∃ σ : Equiv.Perm (Fin 3), ∀ τ, LinExt lock τ → (brokenLocks lock σ).card < kdist σ τ) ↔
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => lock q.1 q.2).card = 1 := by
  simp only [tax_pos_fin3_iff hirr htrans]
  constructor
  · rintro ⟨σ, u, v, w, huv, hvw, huw, hl, huw', hwu, hvw', hwv, -⟩
    rw [Finset.card_eq_one]
    refine ⟨(u, v), ?_⟩
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro hab
      have cover : ∀ x : Fin 3, x = u ∨ x = v ∨ x = w :=
        (by decide : ∀ u v w : Fin 3, u ≠ v → v ≠ w → u ≠ w → ∀ x, x = u ∨ x = v ∨ x = w)
          u v w huv hvw huw
      have hvu : ¬ lock v u := fun h => hirr u (htrans _ _ _ hl h)
      rcases cover a with rfl | rfl | rfl <;> rcases cover b with rfl | rfl | rfl <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd hab (hirr _)
        | exact absurd hab ‹_›
    · rintro ⟨rfl, rfl⟩
      exact hl
  · intro h
    obtain ⟨⟨u, v⟩, hq⟩ := Finset.card_eq_one.mp h
    have hmem : ∀ a b, lock a b ↔ a = u ∧ b = v := by
      intro a b
      have := congrArg (fun s => (a, b) ∈ s) hq
      simpa using this
    have huv : lock u v := (hmem u v).2 ⟨rfl, rfl⟩
    have huv' : u ≠ v := fun e => hirr u (e ▸ huv)
    obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v :=
      (by decide : ∀ u v : Fin 3, u ≠ v → ∃ w : Fin 3, w ≠ u ∧ w ≠ v) u v huv'
    obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = v ∧ σ 1 = w ∧ σ 2 = u :=
      (by decide : ∀ u v w : Fin 3, u ≠ v → w ≠ u → w ≠ v →
        ∃ σ : Equiv.Perm (Fin 3), σ 0 = v ∧ σ 1 = w ∧ σ 2 = u) u v w huv' hwu hwv
    refine ⟨σ, u, v, w, huv', fun e => hwv e.symm, fun e => hwu e.symm, huv, ?_, ?_, ?_, ?_,
      h0, h1, h2⟩ <;> rw [hmem] <;> rintro ⟨h, h'⟩
    · exact hwv h'
    · exact hwu h
    · exact huv' h.symm
    · exact hwu h

/-- **Unique `n = 3` obstruction, Theorem B instance.** For `P = {1 ≺ 2}` on three items,
`σ` has positive tax iff `σ = 231` (`σB`); the other five rankings have zero tax. -/
theorem B_tax_pos_iff (σ : Equiv.Perm (Fin 3)) :
    (∀ τ, LinExt lockB τ → (brokenLocks lockB σ).card < kdist σ τ) ↔ σ = σB := by
  rw [tax_pos_iff_sandwich231 (by decide) (by decide)]
  revert σ
  unfold Sandwich231
  decide

/-- The five rankings other than `231` have zero tax for `P = {1 ≺ 2}`. -/
theorem B_tax_zero_of_ne {σ : Equiv.Perm (Fin 3)} (h : σ ≠ σB) :
    ∃ τ, LinExt lockB τ ∧ kdist σ τ = (brokenLocks lockB σ).card :=
  tax_zero_of_no_sandwich231 (by decide) (by decide) fun hs =>
    h ((B_tax_pos_iff σ).1 ((tax_pos_iff_sandwich231 (by decide) (by decide) σ).2 hs))

/-- Restriction of locks to a sub-pattern. Along an order embedding of positions
`e : Fin m ↪o Fin n`, the `a`-th kept position becomes item `a`, so the restricted ranking is
the identity `1` and `a ≺ b` holds when `σ (e a) ≺ σ (e b)`. -/
def restrictLock (lock : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (e : Fin m ↪o Fin n) (a b : Fin m) : Prop :=
  lock (σ (e a)) (σ (e b))

instance (lock : Fin n → Fin n → Prop) [DecidableRel lock] (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (e : Fin m ↪o Fin n) : DecidableRel (restrictLock lock σ e) := fun a b => by
  unfold restrictLock
  infer_instance

omit [DecidableRel lock] in
lemma restrictLock_irrefl (hirr : ∀ u, ¬ lock u u) (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (e : Fin m ↪o Fin n) : ∀ a, ¬ restrictLock lock σ e a a :=
  fun _ => hirr _

omit [DecidableRel lock] in
lemma restrictLock_trans (htrans : ∀ u v w, lock u v → lock v w → lock u w)
    (σ : Equiv.Perm (Fin n)) {m : ℕ} (e : Fin m ↪o Fin n) :
    ∀ a b c, restrictLock lock σ e a b → restrictLock lock σ e b c →
      restrictLock lock σ e a c :=
  fun _ _ _ => htrans _ _ _

omit [DecidableRel lock] in
/-- A sandwich in a restriction is a sandwich in the original. -/
theorem sandwich231_of_restrict {σ : Equiv.Perm (Fin n)} {m : ℕ} (e : Fin m ↪o Fin n)
    (hs : Sandwich231 (restrictLock lock σ e) 1) : Sandwich231 lock σ := by
  obtain ⟨a, b, c, hab, hbc, h⟩ := hs
  exact ⟨e a, e b, e c, e.lt_iff_lt.2 hab, e.lt_iff_lt.2 hbc, h⟩

omit [DecidableRel lock] in
/-- **The obstruction is a 3-element pattern.** `σ` has a 231 sandwich iff some restriction
to three positions is itself a sandwich. -/
theorem sandwich231_iff_exists_restrict (σ : Equiv.Perm (Fin n)) :
    Sandwich231 lock σ ↔ ∃ e : Fin 3 ↪o Fin n, Sandwich231 (restrictLock lock σ e) 1 := by
  refine ⟨fun hs => ?_, fun ⟨e, he⟩ => sandwich231_of_restrict e he⟩
  obtain ⟨i, j, k, hij, hjk, h⟩ := hs
  have hmono : StrictMono (![i, j, k] : Fin 3 → Fin n) := by
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
    exact ⟨hij, hjk⟩
  exact ⟨OrderEmbedding.ofStrictMono _ hmono, 0, 1, 2, by decide, by decide, h⟩

/-- **Deletion minimality.** Restricting `(P, σ)` to any proper subset `S` of the positions
`{i, j, k}` of a 231 sandwich (`S.orderEmbOfFin`) leaves a strict partial order with zero
tax. (The restriction has at most two items, so the sandwich hypothesis is not used.) -/
theorem restrict_sandwich231_tax_zero (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n))
    {i j k : Fin n} (_hs : i < j ∧ j < k ∧ lock (σ k) (σ i) ∧
      ¬ lock (σ i) (σ j) ∧ ¬ lock (σ j) (σ i) ∧ ¬ lock (σ j) (σ k) ∧ ¬ lock (σ k) (σ j))
    (S : Finset (Fin n)) (hS : S ⊂ {i, j, k}) :
    ∃ τ, LinExt (restrictLock lock σ (S.orderEmbOfFin rfl)) τ ∧
      kdist 1 τ = (brokenLocks (restrictLock lock σ (S.orderEmbOfFin rfl)) 1).card := by
  have hcard : S.card ≤ 2 := by
    have h1 := Finset.card_lt_card hS
    have h2 := Finset.card_le_three (a := i) (b := j) (c := k)
    omega
  exact tax_zero_of_le_two hcard (restrictLock_irrefl hirr σ _) (restrictLock_trans htrans σ _) 1

end Minimal

end SwapDistance
