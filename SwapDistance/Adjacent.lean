/-
L1–L3. One adjacent swap flips one pair and changes Kendall distance by exactly one.
A swap path from `rs` is at least that long, and some path attains it.
-/

module

public import SwapDistance.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

@[simp] lemma adjSwap_lo (k : Fin (n - 1)) : adjSwap k (lo k) = hi k := by
  simp [adjSwap, Equiv.swap_apply_left]

@[simp] lemma adjSwap_hi (k : Fin (n - 1)) : adjSwap k (hi k) = lo k := by
  simp [adjSwap, Equiv.swap_apply_right]

@[simp] lemma adjSwap_symm (k : Fin (n - 1)) : (adjSwap k).symm = adjSwap k := by
  simp [adjSwap, Equiv.symm_swap]

@[simp] lemma adjSwap_mul_self (k : Fin (n - 1)) : adjSwap k * adjSwap k = 1 := by
  simp [adjSwap, Equiv.Perm.mul_def, Equiv.swap_swap, Equiv.Perm.one_def]

lemma swapped_ne (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    p (lo k) ≠ p (hi k) := by
  intro h
  exact (lo_lt_hi k).ne (p.injective h)

lemma symm_mul_adjSwap (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    (p * adjSwap k).symm = adjSwap k * p.symm := by
  rw [← Equiv.Perm.inv_def, mul_inv_rev]
  simp [Equiv.Perm.inv_def, adjSwap_symm]

lemma symm_mul_adjSwap_apply (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) (x : Fin n) :
    (p * adjSwap k).symm x = adjSwap k (p.symm x) := by
  rw [symm_mul_adjSwap, Equiv.Perm.mul_apply]

lemma val_adjSwap (k : Fin (n - 1)) (x : Fin n) :
    (adjSwap k x).val =
      if x.val = k.val then k.val + 1
      else if x.val = k.val + 1 then k.val
      else x.val := by
  simp only [adjSwap, Equiv.swap_apply_def]
  by_cases hlo : x = lo k
  · have hx : x.val = k.val := by
      simpa [lo_val] using congrArg Fin.val hlo
    simp [hlo, hi_val]
  · by_cases hhi : x = hi k
    · have hx : x.val = k.val + 1 := by
        simpa [hi_val] using congrArg Fin.val hhi
      have hne : hi k ≠ lo k := (lo_ne_hi k).symm
      simp [hhi, hne, lo_val]
    · have hx1 : x.val ≠ k.val := by
        intro hv
        exact hlo (Fin.ext (by simpa [lo_val] using hv))
      have hx2 : x.val ≠ k.val + 1 := by
        intro hv
        exact hhi (Fin.ext (by simpa [hi_val] using hv))
      simp [hlo, hhi, hx1, hx2]

/-- Off the transposed pair, an adjacent swap preserves position order. -/
lemma adjSwap_lt_iff_preserve (k : Fin (n - 1)) {u v : Fin n}
    (h1 : ¬ (u = lo k ∧ v = hi k)) (h2 : ¬ (u = hi k ∧ v = lo k)) :
    adjSwap k u < adjSwap k v ↔ u < v := by
  have h1' : ¬ (u.val = k.val ∧ v.val = k.val + 1) := by
    intro h
    exact h1 ⟨Fin.ext (by simpa [lo_val] using h.1), Fin.ext (by simpa [hi_val] using h.2)⟩
  have h2' : ¬ (u.val = k.val + 1 ∧ v.val = k.val) := by
    intro h
    exact h2 ⟨Fin.ext (by simpa [hi_val] using h.1), Fin.ext (by simpa [lo_val] using h.2)⟩
  constructor
  · intro h
    rw [Fin.lt_def] at h ⊢
    rw [val_adjSwap, val_adjSwap] at h
    split_ifs at h <;> omega
  · intro h
    rw [Fin.lt_def] at h ⊢
    rw [val_adjSwap, val_adjSwap]
    split_ifs <;> omega

lemma pos_lo (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    p.symm (p (lo k)) = lo k :=
  p.symm_apply_apply _

lemma pos_hi (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    p.symm (p (hi k)) = hi k :=
  p.symm_apply_apply _

/-- L1, ascent. Swapping an in-order adjacent pair adds exactly that pair to `Inv`. -/
theorem L1_invSet_ascent (p : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hab : p (lo k) < p (hi k)) :
    invSet (p * adjSwap k) = insert (p (lo k), p (hi k)) (invSet p) := by
  set a := p (lo k)
  set b := p (hi k)
  set s := adjSwap k
  have hsym : ∀ x, (p * s).symm x = s (p.symm x) := fun x => symm_mul_adjSwap_apply p k x
  apply Finset.ext
  rintro ⟨i, j⟩
  simp only [mem_invSet, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · intro ⟨hij, hpos⟩
    rw [hsym, hsym] at hpos
    by_cases hpair : i = a ∧ j = b
    · exact Or.inl hpair
    · refine Or.inr ⟨hij, ?_⟩
      have hne1 : ¬ (p.symm j = lo k ∧ p.symm i = hi k) := by
        intro ⟨hj, hi⟩
        have hj' : j = a := by
          simpa [hj, a] using (p.apply_symm_apply j).symm
        have hi' : i = b := by
          simpa [hi, b] using (p.apply_symm_apply i).symm
        exact (lt_asymm hab (by simpa [hi', hj'] using hij)).elim
      have hne2 : ¬ (p.symm j = hi k ∧ p.symm i = lo k) := by
        intro ⟨hj, hi⟩
        have hi' : i = a := by
          simpa [hi, a] using (p.apply_symm_apply i).symm
        have hj' : j = b := by
          simpa [hj, b] using (p.apply_symm_apply j).symm
        exact hpair ⟨hi', hj'⟩
      exact (adjSwap_lt_iff_preserve k hne1 hne2).1 hpos
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨hij, hinv⟩
    · refine ⟨hab, ?_⟩
      rw [hsym, hsym, pos_lo, pos_hi, adjSwap_hi, adjSwap_lo]
      exact lo_lt_hi k
    · refine ⟨hij, ?_⟩
      rw [hsym, hsym]
      have hne1 : ¬ (p.symm j = lo k ∧ p.symm i = hi k) := by
        intro ⟨hj, hi⟩
        have hj' : j = a := by
          simpa [hj, a] using (p.apply_symm_apply j).symm
        have hi' : i = b := by
          simpa [hi, b] using (p.apply_symm_apply i).symm
        exact (lt_asymm hab (by simpa [hi', hj'] using hij)).elim
      have hne2 : ¬ (p.symm j = hi k ∧ p.symm i = lo k) := by
        intro ⟨hj, hi⟩
        have : p.symm j < p.symm i := hinv
        rw [hj, hi] at this
        exact (lt_asymm (lo_lt_hi k) this).elim
      exact (adjSwap_lt_iff_preserve k hne1 hne2).2 hinv

/-- L1, descent. Swapping an inverted adjacent pair removes exactly that pair from `Inv`. -/
theorem L1_invSet_descent (p : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hba : p (hi k) < p (lo k)) :
    invSet (p * adjSwap k) = (invSet p).erase (p (hi k), p (lo k)) := by
  set a := p (lo k)
  set b := p (hi k)
  set s := adjSwap k
  have hsym : ∀ x, (p * s).symm x = s (p.symm x) := fun x => symm_mul_adjSwap_apply p k x
  apply Finset.ext
  rintro ⟨i, j⟩
  simp only [mem_invSet, Finset.mem_erase]
  constructor
  · intro ⟨hij, hpos⟩
    rw [hsym, hsym] at hpos
    have hne : (i, j) ≠ (b, a) := by
      intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hpos' : s (p.symm a) < s (p.symm b) := by
        simpa [a, b] using hpos
      rw [pos_lo, pos_hi, adjSwap_lo, adjSwap_hi] at hpos'
      exact (lt_asymm (lo_lt_hi k) hpos').elim
    have hne1 : ¬ (p.symm j = lo k ∧ p.symm i = hi k) := by
      intro ⟨hj, hi⟩
      rw [hj, hi, adjSwap_lo, adjSwap_hi] at hpos
      exact (lt_asymm (lo_lt_hi k) hpos).elim
    have hne2 : ¬ (p.symm j = hi k ∧ p.symm i = lo k) := by
      intro ⟨hj, hi⟩
      have hi' : i = a := by
        simpa [hi, a] using (p.apply_symm_apply i).symm
      have hj' : j = b := by
        simpa [hj, b] using (p.apply_symm_apply j).symm
      exact (lt_asymm hba (by simpa [hi', hj'] using hij)).elim
    exact ⟨hne, hij, (adjSwap_lt_iff_preserve k hne1 hne2).1 hpos⟩
  · intro ⟨hne, hij, hinv⟩
    refine ⟨hij, ?_⟩
    rw [hsym, hsym]
    have hne1 : ¬ (p.symm j = lo k ∧ p.symm i = hi k) := by
      intro ⟨hj, hi⟩
      have hi' : i = b := by
        simpa [hi, b] using (p.apply_symm_apply i).symm
      have hj' : j = a := by
        simpa [hj, a] using (p.apply_symm_apply j).symm
      exact hne (Prod.ext hi' hj')
    have hne2 : ¬ (p.symm j = hi k ∧ p.symm i = lo k) := by
      intro ⟨hj, hi⟩
      rw [hj, hi] at hinv
      exact (lt_asymm (lo_lt_hi k) hinv).elim
    exact (adjSwap_lt_iff_preserve k hne1 hne2).2 hinv

lemma L1_ascent_not_mem (p : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (_hab : p (lo k) < p (hi k)) :
    (p (lo k), p (hi k)) ∉ invSet p := by
  intro h
  have hpos : p.symm (p (hi k)) < p.symm (p (lo k)) := (mem_invSet.mp h).2
  rw [pos_hi, pos_lo] at hpos
  exact (lt_asymm (lo_lt_hi k) hpos).elim

lemma L1_descent_mem (p : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hba : p (hi k) < p (lo k)) :
    (p (hi k), p (lo k)) ∈ invSet p := by
  refine mem_invSet.mpr ⟨hba, ?_⟩
  rw [pos_lo, pos_hi]
  exact lo_lt_hi k

/-- L1. An adjacent swap changes `d` by exactly `+1` on an ascent and exactly `-1` on a descent. -/
theorem L1_kendall_adjSwap (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    kendall (p * adjSwap k) =
      if p (lo k) < p (hi k) then kendall p + 1 else kendall p - 1 := by
  by_cases hab : p (lo k) < p (hi k)
  · have hset := L1_invSet_ascent p k hab
    have hnot := L1_ascent_not_mem p k hab
    simp [kendall, hab, hset, Finset.card_insert_of_notMem hnot]
  · have hdesc : p (hi k) < p (lo k) := by
      have hle : p (hi k) ≤ p (lo k) := le_of_not_gt hab
      exact lt_of_le_of_ne hle (swapped_ne p k).symm
    have hset := L1_invSet_descent p k hdesc
    have hmem := L1_descent_mem p k hdesc
    have hcard : kendall (p * adjSwap k) + 1 = kendall p := by
      rw [kendall, kendall, hset, Finset.card_erase_of_mem hmem]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩))
    simp [hab]
    omega

/-- Swap positions, in order, starting from `rs`. -/
def applySwaps (L : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  L.foldl (fun q k => q * adjSwap k) 1

@[simp] lemma applySwaps_nil : applySwaps ([] : List (Fin (n - 1))) = 1 := rfl

lemma applySwaps_append_singleton (L : List (Fin (n - 1))) (k : Fin (n - 1)) :
    applySwaps (L ++ [k]) = applySwaps L * adjSwap k := by
  simp [applySwaps, List.foldl_append]

@[simp] lemma kendall_one : kendall (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [kendall]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  rcases q with ⟨i, j⟩
  rcases mem_invSet.mp hq with ⟨hij, hji⟩
  have hji' : j < i := by
    simpa [Equiv.Perm.one_def] using hji
  exact (lt_asymm hij hji').elim

lemma kendall_mul_adj_le (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    kendall (p * adjSwap k) ≤ kendall p + 1 := by
  rw [L1_kendall_adjSwap]
  split_ifs <;> omega

lemma kendall_foldl_le (L : List (Fin (n - 1))) (p : Equiv.Perm (Fin n)) :
    kendall (L.foldl (fun q k => q * adjSwap k) p) ≤ kendall p + L.length := by
  induction L generalizing p with
  | nil => simp
  | cons k L ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := kendall_mul_adj_le p k
    have h2 := ih (p * adjSwap k)
    omega

/-- L2. Every adjacent-swap path from `rs` to its endpoint has length at least `d` of that endpoint. -/
theorem L2_swapPath_ge_kendall (L : List (Fin (n - 1))) :
    kendall (applySwaps L) ≤ L.length := by
  simpa [applySwaps, kendall_one] using kendall_foldl_le L (1 : Equiv.Perm (Fin n))

lemma kendall_eq_zero_iff (p : Equiv.Perm (Fin n)) : kendall p = 0 ↔ p = 1 := by
  constructor
  · intro h
    have hempty : invSet p = ∅ := Finset.card_eq_zero.mp h
    have hmono : Monotone p.symm := by
      intro i j hij
      by_contra hbad
      have hlt : p.symm j < p.symm i := (not_le).mp hbad
      have hilt : i < j := lt_of_le_of_ne hij (by
        intro heq
        subst heq
        exact (lt_irrefl _) hlt)
      have hmem : (i, j) ∈ invSet p := mem_invSet.mpr ⟨hilt, hlt⟩
      simp [hempty] at hmem
    have hs : p.symm = 1 := (Equiv.Perm.monotone_iff p.symm).1 hmono
    rw [← Equiv.symm_symm p, hs]
    ext x
    rfl
  · rintro rfl
    simp

lemma lo_eq_castSucc {m : ℕ} (i : Fin m) : lo (n := m + 1) i = i.castSucc := by
  apply Fin.ext
  simp

lemma hi_eq_succ {m : ℕ} (i : Fin m) : hi (n := m + 1) i = i.succ := by
  apply Fin.ext
  simp [Fin.val_succ]

/-- L3, first half. If `p` is not `rs`, some adjacent pair is inverted. -/
theorem L3_exists_adjacent_inversion (p : Equiv.Perm (Fin n)) (hp : p ≠ 1) :
    ∃ k : Fin (n - 1), p (hi k) < p (lo k) := by
  cases n with
  | zero =>
    exfalso
    apply hp
    ext i
    exact i.elim0
  | succ m =>
    by_cases hmon : Monotone (p : Fin (m + 1) → Fin (m + 1))
    · exact (hp ((Equiv.Perm.monotone_iff p).1 hmon)).elim
    · rw [Fin.monotone_iff_le_succ] at hmon
      obtain ⟨i, hi⟩ := (not_forall).1 hmon
      refine ⟨i, ?_⟩
      have hlt : p i.succ < p i.castSucc := lt_of_not_ge hi
      simpa [hi_eq_succ, lo_eq_castSucc] using hlt

/-- L3. `rs` reaches `p` by exactly `d(p)` adjacent swaps. -/
theorem L3_exists_swapPath (p : Equiv.Perm (Fin n)) :
    ∃ L : List (Fin (n - 1)), L.length = kendall p ∧ applySwaps L = p := by
  suffices ∀ m, ∀ q : Equiv.Perm (Fin n), kendall q = m →
      ∃ L : List (Fin (n - 1)), L.length = m ∧ applySwaps L = q by
    exact this (kendall p) p rfl
  intro m
  induction m with
  | zero =>
    intro q hq
    have hq1 : q = 1 := (kendall_eq_zero_iff q).1 hq
    subst hq1
    exact ⟨[], by simp⟩
  | succ m ih =>
    intro q hq
    have hq1 : q ≠ 1 := by
      intro h
      have : kendall q = 0 := by simp [h]
      omega
    obtain ⟨k, hk⟩ := L3_exists_adjacent_inversion q hq1
    have hdrop : kendall (q * adjSwap k) + 1 = kendall q := by
      have hform := L1_kendall_adjSwap q k
      have hnot : ¬ q (lo k) < q (hi k) := not_lt_of_gt hk
      simp [hnot] at hform
      omega
    have hm : kendall (q * adjSwap k) = m := by omega
    obtain ⟨L, hL, happly⟩ := ih (q * adjSwap k) hm
    refine ⟨L ++ [k], ?_, ?_⟩
    · simp [hL]
    · rw [applySwaps_append_singleton, happly]
      simp [mul_assoc]

/-- Kendall lemma: the adjacent-swap distance from `rs` to `p` equals `|Inv(p)|`. -/
theorem kendall_swapDistance (p : Equiv.Perm (Fin n)) :
    (∃ L : List (Fin (n - 1)), L.length = kendall p ∧ applySwaps L = p) ∧
      (∀ L : List (Fin (n - 1)), applySwaps L = p → kendall p ≤ L.length) := by
  refine ⟨L3_exists_swapPath p, ?_⟩
  intro L hL
  simpa [hL] using L2_swapPath_ge_kendall L

end SwapDistance
