/-
Theorem A. With the tie rule and the absolute imbalance `Δ = |S|`, the
minimum adjacent-swap distance from `rs` into `{Δ ≤ Δ*}` is
`K* = (Δ0 - Δ* + 1) / 2`, provided `1 ≤ Δ* ∨ Even (S rs)`.
That hypothesis is exactly the parity adjustment: it holds for
`Δ* = max(D, Δ0 mod 2)`, and it fails precisely when the raw target is empty.
-/

module

public import SwapDistance.Attribute
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.OrderDual

@[expose] public section

namespace SwapDistance

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- `⌈(Δ0 - Δ*) / 2⌉` in `ℕ`. If `Δ0 ≤ Δ*` the difference underflows and the value is `0`. -/
def Kstar (Δ0 Δstar : ℕ) : ℕ :=
  (Δ0 - Δstar + 1) / 2

/-- Reachability of `{Δ ≤ Δ*}`. Odd `S` never has `Δ = 0`, so `Δ* = 0` is empty in that case. -/
def feasible (Δstar : ℕ) (s : ℤ) : Prop :=
  1 ≤ Δstar ∨ Even s

/-- The repository threshold `max(D, Δ0 mod 2)`. -/
def adjustedStar (Δ0 raw : ℕ) : ℕ :=
  max raw (Δ0 % 2)

lemma Kstar_eq_zero_iff (Δ0 Δstar : ℕ) : Kstar Δ0 Δstar = 0 ↔ Δ0 ≤ Δstar := by
  unfold Kstar
  omega

lemma Kstar_pred (Δ0 Δstar : ℕ) (hgt : Δstar < Δ0) (_h2 : 2 ≤ Δ0) :
    Kstar (Δ0 - 2) Δstar = Kstar Δ0 Δstar - 1 := by
  unfold Kstar
  omega

theorem Kstar_le_of_fair (a : Fin n → α) (p : Equiv.Perm (Fin n)) (Δstar : ℕ)
    (hfair : delta a p ≤ Δstar) :
    Kstar (delta a 1) Δstar ≤ kendall p := by
  have hlow := delta_lower_kendall a p
  have hsum : delta a 1 ≤ Δstar + 2 * kendall p :=
    Nat.le_trans hlow (Nat.add_le_add_right hfair _)
  unfold Kstar
  omega

theorem parity_of_rankings (a : Fin n → α) (p : Equiv.Perm (Fin n)) :
    Even (S a p) ↔ Even (S a (1 : Equiv.Perm (Fin n))) := by
  obtain ⟨L, _, happly⟩ := L3_exists_swapPath p
  have hdvd := S_path_even a (1 : Equiv.Perm (Fin n)) L
  rw [← applySwaps_eq_applyFrom, happly] at hdvd
  have he : Even (S a p - S a 1) := (Int.even_iff).2 (Int.emod_eq_zero_of_dvd hdvd)
  exact (Int.even_sub).1 he

theorem adjusted_feasible (a : Fin n → α) (raw : ℕ) :
    feasible (adjustedStar (delta a 1) raw) (S a 1) := by
  unfold feasible adjustedStar
  by_cases h : Even (S a 1)
  · exact Or.inr h
  · left
    have hodd : ¬ Even (delta a 1) := (delta_even_iff a 1).not.mpr h
    have hmod : delta a 1 % 2 = 1 := (Nat.not_even_iff).mp hodd
    omega

/-- Without the parity adjustment, an odd `Δ0` and raw threshold `0` has no feasible ranking. -/
theorem raw_target_empty_of_odd (a : Fin n → α) (p : Equiv.Perm (Fin n))
    (hodd : ¬ Even (S a 1)) : ¬ delta a p ≤ 0 := by
  have hpar : ¬ Even (S a p) := (parity_of_rankings a p).not.mpr hodd
  have hdelta : ¬ Even (delta a p) := (delta_even_iff a p).not.mpr hpar
  have hmod : delta a p % 2 = 1 := (Nat.not_even_iff).mp hdelta
  omega

theorem exists_strict_ascent (a : Fin n → α) (p : Equiv.Perm (Fin n)) (hS : 0 < S a p) :
    ∃ k : Fin (n - 1), a (p (lo k)) < a (p (hi k)) := by
  cases n with
  | zero =>
    simp [S, strictPairs] at hS
  | succ m =>
    by_contra hno
    have hanti : Antitone (fun i => a (p i)) := by
      rw [Fin.antitone_iff_succ_le]
      intro i
      have hnot : ¬ a (p (lo i)) < a (p (hi i)) := fun h => hno ⟨i, h⟩
      have hle : a (p (hi i)) ≤ a (p (lo i)) := le_of_not_gt hnot
      simpa [hi_eq_succ, lo_eq_castSucc] using hle
    have hterm : ∀ q ∈ strictPairs (m + 1), sgnPair (a (p q.1)) (a (p q.2)) ≤ 0 := by
      intro q hq
      have hij := mem_strictPairs.mp hq
      have hle : a (p q.2) ≤ a (p q.1) := hanti hij.le
      unfold sgnPair
      by_cases hlt : a (p q.1) < a (p q.2)
      · exact (not_lt_of_ge hle hlt).elim
      · by_cases hgt : a (p q.2) < a (p q.1)
        · simp [hlt, hgt]
        · simp [hlt, hgt]
    have hsum : S a p ≤ 0 := by
      unfold S
      exact le_trans (Finset.sum_le_sum hterm) (by simp [Finset.sum_const_zero])
    omega

lemma S_orderDual (a : Fin n → α) (p : Equiv.Perm (Fin n)) :
    S (fun i => OrderDual.toDual (a i)) p = - S a p := by
  simp only [S, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro q _
  show sgnPair (OrderDual.toDual (a (p q.1))) (OrderDual.toDual (a (p q.2))) =
    - sgnPair (a (p q.1)) (a (p q.2))
  rw [← sgnPair_swap (a (p q.1)) (a (p q.2))]
  simp [sgnPair, OrderDual.toDual_lt_toDual]

theorem exists_strict_descent (a : Fin n → α) (p : Equiv.Perm (Fin n)) (hS : S a p < 0) :
    ∃ k : Fin (n - 1), a (p (hi k)) < a (p (lo k)) := by
  have hpos : 0 < S (fun i => OrderDual.toDual (a i)) p := by
    rw [S_orderDual]
    omega
  obtain ⟨k, hk⟩ := exists_strict_ascent (fun i => OrderDual.toDual (a i)) p hpos
  refine ⟨k, ?_⟩
  simpa [OrderDual.toDual_lt_toDual] using hk

theorem exists_kStar_step (a : Fin n → α) (p : Equiv.Perm (Fin n)) (Δstar : ℕ)
    (hgt : Δstar < delta a p) (hfeas : feasible Δstar (S a p)) :
    ∃ k : Fin (n - 1),
      Kstar (delta a (p * adjSwap k)) Δstar = Kstar (delta a p) Δstar - 1 := by
  have h2 : 2 ≤ delta a p := by
    rcases hfeas with h1 | he
    · omega
    · obtain ⟨t, ht⟩ := (delta_even_iff a p).2 he
      have ht0 : t ≠ 0 := by
        intro h0
        have : delta a p = 0 := by simp [ht, h0]
        omega
      omega
  by_cases hpos : 0 < S a p
  · obtain ⟨k, hk⟩ := exists_strict_ascent a p hpos
    have hsgn : sgnPair (a (p (lo k))) (a (p (hi k))) = 1 := by simp [sgnPair, hk]
    have hS' : S a (p * adjSwap k) = S a p - 2 := by
      rw [S_adjSwap, hsgn]
      omega
    have hnn : 0 ≤ S a p - 2 := by
      have hnat : ((S a p).natAbs : ℤ) = S a p := Int.natAbs_of_nonneg (le_of_lt hpos)
      have : 2 ≤ (S a p).natAbs := by simpa [delta] using h2
      omega
    have hdelta : delta a (p * adjSwap k) = delta a p - 2 := by
      have hnat : ((S a p).natAbs : ℤ) = S a p := Int.natAbs_of_nonneg (le_of_lt hpos)
      have hnat' : ((S a (p * adjSwap k)).natAbs : ℤ) = S a p - 2 := by
        rw [hS']
        exact Int.natAbs_of_nonneg hnn
      have : (S a (p * adjSwap k)).natAbs = (S a p).natAbs - 2 := by omega
      simpa [delta] using this
    refine ⟨k, ?_⟩
    rw [hdelta]
    exact Kstar_pred (delta a p) Δstar hgt h2
  · have hneg : S a p < 0 := by
      have hne : S a p ≠ 0 := by
        intro h0
        have : delta a p = 0 := by simp [delta, h0]
        omega
      omega
    obtain ⟨k, hk⟩ := exists_strict_descent a p hneg
    have hsgn : sgnPair (a (p (lo k))) (a (p (hi k))) = -1 := by
      simp [sgnPair, hk, not_lt_of_gt hk]
    have hS' : S a (p * adjSwap k) = S a p + 2 := by
      rw [S_adjSwap, hsgn]
      omega
    have hnp : S a p + 2 ≤ 0 := by
      have hnat : ((S a p).natAbs : ℤ) = - S a p := by
        rw [← Int.natAbs_neg]
        exact Int.natAbs_of_nonneg (by omega : 0 ≤ - S a p)
      have : 2 ≤ (S a p).natAbs := by simpa [delta] using h2
      omega
    have hdelta : delta a (p * adjSwap k) = delta a p - 2 := by
      have hnat : ((S a p).natAbs : ℤ) = - S a p := by
        rw [← Int.natAbs_neg]
        exact Int.natAbs_of_nonneg (by omega : 0 ≤ - S a p)
      have hnat' : ((S a (p * adjSwap k)).natAbs : ℤ) = - (S a p + 2) := by
        rw [hS', ← Int.natAbs_neg]
        exact Int.natAbs_of_nonneg (by omega : 0 ≤ - (S a p + 2))
      have : (S a (p * adjSwap k)).natAbs = (S a p).natAbs - 2 := by omega
      simpa [delta] using this
    refine ⟨k, ?_⟩
    rw [hdelta]
    exact Kstar_pred (delta a p) Δstar hgt h2

theorem feasible_preserved (a : Fin n → α) (p : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (Δstar : ℕ) (hfeas : feasible Δstar (S a p)) :
    feasible Δstar (S a (p * adjSwap k)) := by
  rcases hfeas with h1 | he
  · exact Or.inl h1
  · right
    have hdiff : S a (p * adjSwap k) - S a p =
        -2 * sgnPair (a (p (lo k))) (a (p (hi k))) := by
      rw [S_adjSwap]
      omega
    have heven : Even (S a (p * adjSwap k) - S a p) := by
      rw [hdiff]
      refine ⟨-sgnPair (a (p (lo k))) (a (p (hi k))), ?_⟩
      rw [neg_mul, two_mul, neg_add]
    have hiff : Even (S a (p * adjSwap k)) ↔ Even (S a p) := (Int.even_sub).1 heven
    exact hiff.mpr he 

theorem exists_fair_path (a : Fin n → α) (Δstar : ℕ) (p : Equiv.Perm (Fin n)) (m : ℕ)
    (hK : Kstar (delta a p) Δstar = m) (hfeas : feasible Δstar (S a p)) :
    ∃ q : Equiv.Perm (Fin n), delta a q ≤ Δstar ∧
      ∃ L : List (Fin (n - 1)), applyFrom p L = q ∧ L.length = m := by
  induction m generalizing p with
  | zero =>
    exact ⟨p, (Kstar_eq_zero_iff _ _).1 hK, [], rfl, rfl⟩
  | succ m ih =>
    have hgt : Δstar < delta a p := by
      have hne : Kstar (delta a p) Δstar ≠ 0 := by simp [hK]
      exact lt_of_not_ge fun hle => hne ((Kstar_eq_zero_iff _ _).2 hle)
    obtain ⟨k, hk⟩ := exists_kStar_step a p Δstar hgt hfeas
    have hfeas' := feasible_preserved a p k Δstar hfeas
    have hm : Kstar (delta a (p * adjSwap k)) Δstar = m := by omega
    obtain ⟨q, hq, L, hL, hlen⟩ := ih (p * adjSwap k) hm hfeas'
    refine ⟨q, hq, k :: L, ?_, ?_⟩
    · simpa [applyFrom_cons] using hL
    · simp [hlen]

/-- Theorem A. Minimum Kendall distance into `{Δ ≤ Δ*}`, and a swap path of that length. -/
theorem theoremA (a : Fin n → α) (Δstar : ℕ) (hfeas : feasible Δstar (S a 1)) :
    (∀ p : Equiv.Perm (Fin n), delta a p ≤ Δstar → Kstar (delta a 1) Δstar ≤ kendall p) ∧
    (∃ q : Equiv.Perm (Fin n), delta a q ≤ Δstar ∧ kendall q = Kstar (delta a 1) Δstar ∧
      ∃ L : List (Fin (n - 1)), applySwaps L = q ∧ L.length = Kstar (delta a 1) Δstar) := by
  refine ⟨fun p hfair => Kstar_le_of_fair a p Δstar hfair, ?_⟩
  obtain ⟨q, hq, L, hL, hlen⟩ :=
    exists_fair_path a Δstar (1 : Equiv.Perm (Fin n)) (Kstar (delta a 1) Δstar) rfl hfeas
  have hlen' : L.length = Kstar (delta a 1) Δstar := hlen
  have happly : applySwaps L = q := by simpa [applySwaps_eq_applyFrom] using hL
  have hupper : kendall q ≤ L.length := by simpa [happly] using L2_swapPath_ge_kendall L
  have hlower : Kstar (delta a 1) Δstar ≤ kendall q := Kstar_le_of_fair a q Δstar hq
  have heq : kendall q = Kstar (delta a 1) Δstar := by omega
  exact ⟨q, hq, heq, L, happly, hlen'⟩

/-- Ties are neither side. Breaking `(1,1,2,2)` into a strict order changes `K*` at raw `3`. -/
theorem tie_break_changes_kStar :
    Kstar (delta (ofList [1, 1, 2, 2]) (1 : Equiv.Perm (Fin 4))) 3 = 1 ∧
      Kstar (delta (ofList [1, 2, 3, 4]) (1 : Equiv.Perm (Fin 4))) 3 = 2 := by
  decide

end SwapDistance
