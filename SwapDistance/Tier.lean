/-
L4–L6. For every tier function `f`, the minimum of `d` on `T_f` is `|V_f|`,
and the minimum number of adjacent swaps from `rs` into `T_f` is the same number.
The stable sort `Tuple.sort f` attains both, and it is the unique closest ranking.
`T_front` and `T_layers` are the two instances used by the pipeline.
-/

module

public import SwapDistance.Adjacent

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

/-- L4. A tier-monotone ranking inverts every out-of-tier pair. -/
theorem L4_V_subset_invSet {β : Type*} [LinearOrder β] (f : Fin n → β)
    {p : Equiv.Perm (Fin n)} (hp : InTier f p) : V f ⊆ invSet p := by
  intro q hq
  rcases q with ⟨i, j⟩
  obtain ⟨hij, hf⟩ := mem_V.mp hq
  have hpos : p.symm j < p.symm i := by
    by_contra hnot
    have hle : p.symm i ≤ p.symm j := le_of_not_gt hnot
    have hlt : p.symm i < p.symm j := lt_of_le_of_ne hle (by
      intro heq
      exact hij.ne (p.symm.injective heq))
    have hmono : f i ≤ f j := by
      have := hp hlt.le
      simpa using this
    exact not_lt_of_ge hmono hf
  exact mem_invSet.mpr ⟨hij, hpos⟩

/-- L4, cardinal form. `d(p) ≥ |V_f|` for every `p` in `T_f`. -/
theorem L4_kendall_ge_V {β : Type*} [LinearOrder β] (f : Fin n → β)
    {p : Equiv.Perm (Fin n)} (hp : InTier f p) : (V f).card ≤ kendall p :=
  Finset.card_le_card (L4_V_subset_invSet f hp)

/-- Sorting by `(f i, i)` keeps `rs` order inside a tier. -/
lemma sort_stable {β : Type*} [LinearOrder β] (f : Fin n → β) :
    ∀ i j : Fin n, i < j → f (Tuple.sort f i) = f (Tuple.sort f j) →
      Tuple.sort f i < Tuple.sort f j :=
  (Tuple.eq_sort_iff.mp (rfl : Tuple.sort f = Tuple.sort f)).2

/-- L5. Along the stable sort, `i < j` is inverted if and only if `f i > f j`. -/
theorem L5_sort_inverted_iff {β : Type*} [LinearOrder β] (f : Fin n → β)
    {i j : Fin n} (hij : i < j) :
    (Tuple.sort f).symm j < (Tuple.sort f).symm i ↔ f j < f i := by
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hstab := sort_stable f
  constructor
  · intro hpos
    have hle : f j ≤ f i := by
      have hle0 := hmono hpos.le
      simp only [Function.comp_apply] at hle0
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle0
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hfEq : f (σ (σ.symm j)) = f (σ (σ.symm i)) := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact heq
      have hitems : σ (σ.symm j) < σ (σ.symm i) := hstab _ _ hpos hfEq
      have : j < i := by
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hitems
      exact lt_asymm hij this
  · intro hf
    by_contra hnot
    have hle : σ.symm i ≤ σ.symm j := le_of_not_gt hnot
    have hlt : σ.symm i < σ.symm j := lt_of_le_of_ne hle (by
      intro heq
      exact hij.ne (σ.symm.injective heq))
    have : f i ≤ f j := by
      have hle0 := hmono hlt.le
      simp only [Function.comp_apply] at hle0
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle0
    exact not_lt_of_ge this hf

/-- L5. The stable sort lies in `T_f`. -/
theorem L5_inTier_sort {β : Type*} [LinearOrder β] (f : Fin n → β) :
    InTier f (Tuple.sort f) :=
  Tuple.monotone_sort f

/-- L5. The stable sort inverts exactly the out-of-tier pairs. -/
theorem L5_invSet_sort {β : Type*} [LinearOrder β] (f : Fin n → β) :
    invSet (Tuple.sort f) = V f := by
  apply Finset.ext
  rintro ⟨i, j⟩
  simp only [mem_invSet, mem_V]
  constructor
  · rintro ⟨hij, hpos⟩
    exact ⟨hij, (L5_sort_inverted_iff f hij).1 hpos⟩
  · rintro ⟨hij, hf⟩
    exact ⟨hij, (L5_sort_inverted_iff f hij).2 hf⟩

/-- L5. `d` of the stable sort equals `|V_f|`. -/
theorem L5_kendall_sort {β : Type*} [LinearOrder β] (f : Fin n → β) :
    kendall (Tuple.sort f) = (V f).card := by
  simp [kendall, L5_invSet_sort]

/-- The stable sort is the only ranking in `T_f` at distance `|V_f|`. -/
theorem L5_unique_closest {β : Type*} [LinearOrder β] (f : Fin n → β)
    {p : Equiv.Perm (Fin n)} (hp : InTier f p) (hk : kendall p = (V f).card) :
    p = Tuple.sort f := by
  have hsub : V f ⊆ invSet p := L4_V_subset_invSet f hp
  have heq : V f = invSet p :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (by simpa [kendall] using hk))
  rw [Tuple.eq_sort_iff]
  refine ⟨hp, ?_⟩
  intro i j hij hfij
  by_contra hnot
  have hlt : p j < p i := lt_of_le_of_ne (le_of_not_gt hnot) (by
    intro heq
    exact hij.ne (p.injective heq.symm))
  have hmem : (p j, p i) ∈ invSet p := by
    refine mem_invSet.mpr ⟨hlt, ?_⟩
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hij
  have hV : (p j, p i) ∈ V f := by
    rw [heq]
    exact hmem
  have hf := (mem_V.mp hV).2
  exact hf.ne hfij

/-- On layers valued in `{1, 2, …}`, `[ℓ > 1]` cuts out layer `1` against everything else. -/
theorem V_frontKey_eq_VFront (ℓ : Fin n → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    V (frontKey ℓ) = VFront ℓ := by
  apply Finset.ext
  rintro ⟨i, j⟩
  simp only [mem_V, VFront, Finset.mem_filter, Finset.mem_univ, true_and, frontKey]
  constructor
  · intro ⟨hij, hf⟩
    have hi : 1 < ℓ i := by
      by_contra h
      simp [h] at hf
    have hj : ¬ 1 < ℓ j := by
      by_contra h
      simp [hi, h] at hf
    have hj1 : ℓ j = 1 := by
      have hle := hℓ j
      omega
    exact ⟨hij, hi, hj1⟩
  · intro ⟨hij, hi, hj⟩
    simp [hij, hi, hj]

/-- L6. Part A: minimum Kendall distance into `T_f`, and minimum adjacent-swap
distance from `rs` into `T_f`, both equal `|V_f|`. The stable sort attains them
and is the unique closest ranking. -/
theorem L6_tier_distance {β : Type*} [LinearOrder β] (f : Fin n → β) :
    (∀ p : Equiv.Perm (Fin n), InTier f p → (V f).card ≤ kendall p) ∧
    InTier f (Tuple.sort f) ∧
    kendall (Tuple.sort f) = (V f).card ∧
    (∀ p : Equiv.Perm (Fin n), InTier f p → kendall p = (V f).card → p = Tuple.sort f) ∧
    (∃ L : List (Fin (n - 1)), L.length = (V f).card ∧ applySwaps L = Tuple.sort f) ∧
    (∀ L : List (Fin (n - 1)), InTier f (applySwaps L) → (V f).card ≤ L.length) := by
  refine ⟨?lb, L5_inTier_sort f, L5_kendall_sort f, ?uniq, ?path, ?swaps⟩
  · intro p hp
    exact L4_kendall_ge_V f hp
  · intro p hp hk
    exact L5_unique_closest f hp hk
  · obtain ⟨L, hL, happly⟩ := L3_exists_swapPath (Tuple.sort f)
    exact ⟨L, hL.trans (L5_kendall_sort f), happly⟩
  · intro L hT
    exact le_trans (L4_kendall_ge_V f hT) (L2_swapPath_ge_kendall L)

/-- L6 for `T_layers`: non-decreasing layer order. `V ℓ` is the README's `V_layers`. -/
theorem L6_T_layers (ℓ : Fin n → ℕ) :
    (∀ p : Equiv.Perm (Fin n), InTier ℓ p → (V ℓ).card ≤ kendall p) ∧
    InTier ℓ (Tuple.sort ℓ) ∧
    kendall (Tuple.sort ℓ) = (V ℓ).card ∧
    (∀ p : Equiv.Perm (Fin n), InTier ℓ p → kendall p = (V ℓ).card → p = Tuple.sort ℓ) ∧
    (∃ L : List (Fin (n - 1)), L.length = (V ℓ).card ∧ applySwaps L = Tuple.sort ℓ) ∧
    (∀ L : List (Fin (n - 1)), InTier ℓ (applySwaps L) → (V ℓ).card ≤ L.length) :=
  L6_tier_distance ℓ

/-- L6 for `T_front`: the two-block order of `[ℓ > 1]`, layer `≤ 1` before layer `> 1`. -/
theorem L6_T_front (ℓ : Fin n → ℕ) :
    (∀ p : Equiv.Perm (Fin n), InTier (frontKey ℓ) p → (V (frontKey ℓ)).card ≤ kendall p) ∧
    InTier (frontKey ℓ) (Tuple.sort (frontKey ℓ)) ∧
    kendall (Tuple.sort (frontKey ℓ)) = (V (frontKey ℓ)).card ∧
    (∀ p : Equiv.Perm (Fin n), InTier (frontKey ℓ) p →
      kendall p = (V (frontKey ℓ)).card → p = Tuple.sort (frontKey ℓ)) ∧
    (∃ L : List (Fin (n - 1)),
      L.length = (V (frontKey ℓ)).card ∧ applySwaps L = Tuple.sort (frontKey ℓ)) ∧
    (∀ L : List (Fin (n - 1)),
      InTier (frontKey ℓ) (applySwaps L) → (V (frontKey ℓ)).card ≤ L.length) :=
  L6_tier_distance (frontKey ℓ)

end SwapDistance
