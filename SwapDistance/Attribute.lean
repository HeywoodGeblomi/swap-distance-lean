/-
Signed attribute imbalance. Ties contribute to neither side: `sgnPair` is `0`
when the two values are equal. `S` is the position sum `N↗ - N↘`, and `Δ = |S|`.
-/

module

public import SwapDistance.Adjacent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Int

@[expose] public section

namespace SwapDistance

variable {n : ℕ} {α : Type*} [LinearOrder α]

def strictPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2

@[simp] lemma mem_strictPairs {q : Fin n × Fin n} : q ∈ strictPairs n ↔ q.1 < q.2 := by
  simp [strictPairs]

/-- Sign of an ordered attribute pair. Equal values give `0`, not a tie-break. -/
def sgnPair {β : Type*} [LinearOrder β] (x y : β) : ℤ :=
  if x < y then 1 else if y < x then -1 else 0

lemma sgnPair_swap {β : Type*} [LinearOrder β] (x y : β) : sgnPair y x = -sgnPair x y := by
  unfold sgnPair
  by_cases hxy : x < y
  · simp [hxy, not_lt_of_gt hxy]
  · by_cases hyx : y < x
    · simp [hxy, hyx]
    · have heq : x = y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      simp [hxy, hyx, heq]

lemma sgnPair_cases {β : Type*} [LinearOrder β] (x y : β) :
    sgnPair x y = 1 ∨ sgnPair x y = -1 ∨ sgnPair x y = 0 := by
  unfold sgnPair
  by_cases hxy : x < y
  · simp [hxy]
  · by_cases hyx : y < x <;> simp [hxy, hyx]

lemma sgnPair_natAbs_le {β : Type*} [LinearOrder β] (x y : β) : (sgnPair x y).natAbs ≤ 1 := by
  rcases sgnPair_cases x y with h | h | h <;> simp [h]

/-- `S(p) = Σ_{i < j} sgn(a (p i), a (p j))`. -/
def S (a : Fin n → α) (p : Equiv.Perm (Fin n)) : ℤ :=
  ∑ q ∈ strictPairs n, sgnPair (a (p q.1)) (a (p q.2))

/-- `Δ(p) = |S(p)|`. Fairness is this absolute value, not the one-sided `S ≤ Δ*`. -/
def delta (a : Fin n → α) (p : Equiv.Perm (Fin n)) : ℕ :=
  (S a p).natAbs

def nUp (a : Fin n → α) (p : Equiv.Perm (Fin n)) : ℕ :=
  ((strictPairs n).filter fun q => a (p q.1) < a (p q.2)).card

def nDown (a : Fin n → α) (p : Equiv.Perm (Fin n)) : ℕ :=
  ((strictPairs n).filter fun q => a (p q.2) < a (p q.1)).card

lemma sgnPair_trichotomy (x y : α) :
    sgnPair x y = if x < y then (1 : ℤ) else if y < x then -1 else 0 := by
  rfl

/-- `S = N↗ - N↘`. Tied position pairs are in neither count. -/
lemma S_eq_counts (a : Fin n → α) (p : Equiv.Perm (Fin n)) :
    S a p = (nUp a p : ℤ) - nDown a p := by
  unfold S
  have hdis : ∀ q ∈ strictPairs n, a (p q.1) < a (p q.2) → ¬ a (p q.2) < a (p q.1) :=
    fun _ _ hlt hgt => (lt_asymm hlt hgt).elim
  have hsplit : ∀ q ∈ strictPairs n,
      sgnPair (a (p q.1)) (a (p q.2)) =
        (if a (p q.1) < a (p q.2) then (1 : ℤ) else 0) +
          (if a (p q.2) < a (p q.1) then -1 else 0) := by
    intro q hq
    by_cases hlt : a (p q.1) < a (p q.2)
    · simp [sgnPair, hlt, hdis q hq hlt]
    · by_cases hgt : a (p q.2) < a (p q.1) <;> simp [sgnPair, hlt, hgt]
  have hneg : ∀ q ∈ strictPairs n,
      (if a (p q.2) < a (p q.1) then (-1 : ℤ) else 0) =
        -(if a (p q.2) < a (p q.1) then 1 else 0) := by
    intro q _
    by_cases hgt : a (p q.2) < a (p q.1) <;> simp [hgt]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_congr rfl hneg,
    Finset.sum_neg_distrib, Finset.sum_boole, Finset.sum_boole]
  simp [nUp, nDown, sub_eq_add_neg]

/-- Reorder a position pair by the adjacent transposition. -/
def transport (k : Fin (n - 1)) (q : Fin n × Fin n) : Fin n × Fin n :=
  let i := adjSwap k q.1
  let j := adjSwap k q.2
  if i < j then (i, j) else (j, i)

lemma transport_lt (k : Fin (n - 1)) {q : Fin n × Fin n} (hq : q.1 < q.2) :
    (transport k q).1 < (transport k q).2 := by
  unfold transport
  have hne : adjSwap k q.1 ≠ adjSwap k q.2 := fun h => hq.ne ((adjSwap k).injective h)
  by_cases hlt : adjSwap k q.1 < adjSwap k q.2
  · simp [hlt]
  · have hgt : adjSwap k q.2 < adjSwap k q.1 :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    simp [hlt, hgt]

lemma adjSwap_apply_apply (k : Fin (n - 1)) (i : Fin n) :
    adjSwap k (adjSwap k i) = i := by
  rw [← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply]

lemma transport_involution (k : Fin (n - 1)) {q : Fin n × Fin n} (hq : q.1 < q.2) :
    transport k (transport k q) = q := by
  have hne : adjSwap k q.1 ≠ adjSwap k q.2 := fun h => hq.ne ((adjSwap k).injective h)
  unfold transport
  by_cases hlt : adjSwap k q.1 < adjSwap k q.2
  · simp [hlt, adjSwap_apply_apply, hq]
  · have hgt : adjSwap k q.2 < adjSwap k q.1 :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hnot : ¬ q.2 < q.1 := not_lt_of_gt hq
    simp [hlt, hgt, hnot, adjSwap_apply_apply]

lemma transport_mem (k : Fin (n - 1)) {q : Fin n × Fin n} (hq : q ∈ strictPairs n) :
    transport k q ∈ strictPairs n :=
  mem_strictPairs.mpr (transport_lt k (mem_strictPairs.mp hq))

lemma not_swapped_endpoints {k : Fin (n - 1)} {q : Fin n × Fin n}
    (hq : q.1 < q.2) (hne : q ≠ (lo k, hi k)) :
    ¬ (q.1 = lo k ∧ q.2 = hi k) ∧ ¬ (q.1 = hi k ∧ q.2 = lo k) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact hne (Prod.ext h.1 h.2)
  · intro h
    have : hi k < lo k := by simpa [h.1, h.2] using hq
    exact (lt_asymm (lo_lt_hi k) this).elim

lemma transport_eq_images {k : Fin (n - 1)} {q : Fin n × Fin n}
    (hq : q.1 < q.2) (hne : q ≠ (lo k, hi k)) :
    transport k q = (adjSwap k q.1, adjSwap k q.2) := by
  obtain ⟨h1, h2⟩ := not_swapped_endpoints hq hne
  have hlt : adjSwap k q.1 < adjSwap k q.2 := (adjSwap_lt_iff_preserve k h1 h2).2 hq
  simp [transport, hlt]

lemma sgn_after_swap (a : Fin n → α) (p : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (q : Fin n × Fin n) :
    sgnPair (a ((p * adjSwap k) q.1)) (a ((p * adjSwap k) q.2)) =
      sgnPair (a (p (adjSwap k q.1))) (a (p (adjSwap k q.2))) := by
  simp [Equiv.Perm.mul_apply]

/-- The adjacent pair is the only one whose attribute sign changes. -/
theorem S_adjSwap (a : Fin n → α) (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    S a (p * adjSwap k) =
      S a p - 2 * sgnPair (a (p (lo k))) (a (p (hi k))) := by
  let sp : Fin n × Fin n → ℤ := fun q => sgnPair (a (p q.1)) (a (p q.2))
  let sp' : Fin n × Fin n → ℤ :=
    fun q => sgnPair (a ((p * adjSwap k) q.1)) (a ((p * adjSwap k) q.2))
  have hreindex : ∑ q ∈ strictPairs n, sp (transport k q) = ∑ q ∈ strictPairs n, sp q := by
    refine Finset.sum_bij' (fun q _ => transport k q) (fun q _ => transport k q)
      (fun q hq => transport_mem k hq) (fun q hq => transport_mem k hq)
      (fun q hq => transport_involution k (mem_strictPairs.mp hq))
      (fun q hq => transport_involution k (mem_strictPairs.mp hq))
      (fun _ _ => rfl)
  let adj : Fin n × Fin n := (lo k, hi k)
  have hadj : adj ∈ strictPairs n := mem_strictPairs.mpr (lo_lt_hi k)
  have hfix : transport k adj = adj := by
    have hlt : ¬ hi k < lo k := not_lt_of_gt (lo_lt_hi k)
    simp [adj, transport, adjSwap_lo, adjSwap_hi, hlt]
  have hagree : ∀ q ∈ strictPairs n, q ≠ adj → sp' q = sp (transport k q) := by
    intro q hq hne
    have hqlt := mem_strictPairs.mp hq
    have himg := transport_eq_images hqlt (by simpa [adj] using hne)
    simp only [sp, sp', himg, sgn_after_swap]
  have hspec : sp' adj = -sp adj := by
    simp only [sp', sp, adj, Equiv.Perm.mul_apply, adjSwap_lo, adjSwap_hi]
    exact sgnPair_swap _ _
  have hsum' := (Finset.sum_erase_add (strictPairs n) sp' hadj).symm
  have hsumt := (Finset.sum_erase_add (strictPairs n) (fun q => sp (transport k q)) hadj).symm
  have herase : ∑ q ∈ (strictPairs n).erase adj, sp' q =
      ∑ q ∈ (strictPairs n).erase adj, sp (transport k q) := by
    refine Finset.sum_congr rfl ?_
    intro q hq
    exact hagree q (Finset.mem_of_mem_erase hq) (by simpa [adj] using Finset.ne_of_mem_erase hq)
  have htransportSum : ∑ q ∈ strictPairs n, sp (transport k q) =
      ∑ q ∈ (strictPairs n).erase adj, sp (transport k q) + sp adj := by
    simpa [hfix] using hsumt
  calc
    S a (p * adjSwap k) = ∑ q ∈ strictPairs n, sp' q := rfl
    _ = ∑ q ∈ (strictPairs n).erase adj, sp' q + sp' adj := hsum'
    _ = ∑ q ∈ (strictPairs n).erase adj, sp (transport k q) + (-sp adj) := by rw [herase, hspec]
    _ = ∑ q ∈ strictPairs n, sp (transport k q) - 2 * sp adj := by
      have her : ∑ q ∈ (strictPairs n).erase adj, sp (transport k q) =
          ∑ q ∈ strictPairs n, sp (transport k q) - sp adj :=
        eq_sub_of_add_eq (by simpa [add_comm] using htransportSum.symm)
      rw [her, sub_eq_add_neg, add_assoc, ← neg_add, ← two_mul, ← sub_eq_add_neg]
    _ = ∑ q ∈ strictPairs n, sp q - 2 * sp adj := by rw [hreindex]
    _ = S a p - 2 * sgnPair (a (p (lo k))) (a (p (hi k))) := by simp [sp, S, adj]

/-- Paths may start at an arbitrary ranking. `applySwaps` is the case that starts at `rs`. -/
def applyFrom (p : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  L.foldl (fun q k => q * adjSwap k) p

@[simp] lemma applyFrom_nil (p : Equiv.Perm (Fin n)) : applyFrom p [] = p := rfl

lemma applyFrom_cons (p : Equiv.Perm (Fin n)) (k : Fin (n - 1)) (L : List (Fin (n - 1))) :
    applyFrom p (k :: L) = applyFrom (p * adjSwap k) L := by
  simp [applyFrom]

lemma applySwaps_eq_applyFrom (L : List (Fin (n - 1))) :
    applySwaps L = applyFrom 1 L := rfl

lemma S_path_step (a : Fin n → α) (p : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) :
    (S a (applyFrom p L) - S a p).natAbs ≤ 2 * L.length ∧
      2 ∣ S a (applyFrom p L) - S a p := by
  induction L generalizing p with
  | nil =>
    simp [applyFrom]
  | cons k L ih =>
    rw [applyFrom_cons]
    obtain ⟨ihabs, ihdvd⟩ := ih (p * adjSwap k)
    have hstep := S_adjSwap a p k
    have hdiff : S a (p * adjSwap k) - S a p =
        -2 * sgnPair (a (p (lo k))) (a (p (hi k))) := by
      rw [hstep]
      omega
    have hsmall : (S a (p * adjSwap k) - S a p).natAbs ≤ 2 := by
      rw [hdiff, Int.natAbs_mul]
      have hs := sgnPair_natAbs_le (a (p (lo k))) (a (p (hi k)))
      have h2 : ((-2 : ℤ)).natAbs = 2 := by decide
      rw [h2]
      omega
    have hdvd : 2 ∣ S a (p * adjSwap k) - S a p := by
      rw [hdiff]
      refine ⟨-sgnPair (a (p (lo k))) (a (p (hi k))), ?_⟩
      rw [neg_mul, ← mul_neg]
    refine ⟨?_, ?_⟩
    · calc
        (S a (applyFrom (p * adjSwap k) L) - S a p).natAbs
            ≤ (S a (applyFrom (p * adjSwap k) L) - S a (p * adjSwap k)).natAbs +
              (S a (p * adjSwap k) - S a p).natAbs := by
          have hsplit : S a (applyFrom (p * adjSwap k) L) - S a p =
              (S a (applyFrom (p * adjSwap k) L) - S a (p * adjSwap k)) +
                (S a (p * adjSwap k) - S a p) := by omega
          rw [hsplit]
          exact Int.natAbs_add_le _ _
        _ ≤ 2 * L.length + 2 := Nat.add_le_add ihabs hsmall
        _ = 2 * (L.length + 1) := by omega
    · have : S a (applyFrom (p * adjSwap k) L) - S a p =
          (S a (applyFrom (p * adjSwap k) L) - S a (p * adjSwap k)) +
            (S a (p * adjSwap k) - S a p) := by omega
      rw [this]
      exact dvd_add ihdvd hdvd

/-- Any swap path changes `S` by an even integer of absolute value at most twice the length. -/
theorem S_path_bound (a : Fin n → α) (L : List (Fin (n - 1))) :
    (S a (applySwaps L) - S a (1 : Equiv.Perm (Fin n))).natAbs ≤ 2 * L.length :=
  (S_path_step a 1 L).1

theorem S_path_even (a : Fin n → α) (p : Equiv.Perm (Fin n)) (L : List (Fin (n - 1))) :
    2 ∣ S a (applyFrom p L) - S a p :=
  (S_path_step a p L).2

/-- `Δ(p) ≥ Δ(rs) - 2 · d(p)`. -/
theorem delta_lower_kendall (a : Fin n → α) (p : Equiv.Perm (Fin n)) :
    delta a 1 ≤ delta a p + 2 * kendall p := by
  obtain ⟨L, hL, happly⟩ := L3_exists_swapPath p
  have hbound := S_path_bound a L
  rw [happly] at hbound
  have hsplit : S a 1 = S a p + (S a 1 - S a p) := by omega
  have htri := Int.natAbs_add_le (S a p) (S a 1 - S a p)
  rw [← hsplit] at htri
  have hcomm : (S a 1 - S a p).natAbs = (S a p - S a 1).natAbs := by
    rw [← Int.natAbs_neg]
    congr 1
    omega
  have habs : (S a 1 - S a p).natAbs ≤ 2 * kendall p := by
    simpa [hL, hcomm] using hbound
  have : delta a 1 ≤ delta a p + (S a 1 - S a p).natAbs := by
    simpa [delta] using htri
  exact le_trans this (Nat.add_le_add_left habs _)

lemma even_neg_iff (s : ℤ) : Even (-s) ↔ Even s := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [← neg_add, ← hk, neg_neg]⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [hk, neg_add]⟩

lemma even_natAbs_iff (s : ℤ) : Even s.natAbs ↔ Even s := by
  constructor
  · intro h
    rcases Int.natAbs_eq s with hs | hs
    · rw [hs]
      exact (Int.even_coe_nat s.natAbs).2 h
    · rw [hs]
      exact (even_neg_iff ((s.natAbs : ℤ))).2 ((Int.even_coe_nat s.natAbs).2 h)
  · intro h
    rcases Int.natAbs_eq s with hs | hs
    · exact (Int.even_coe_nat s.natAbs).1 (hs ▸ h)
    · let m : ℕ := s.natAbs
      have hs' : s = - (m : ℤ) := hs
      have hneg : Even (-s) := (even_neg_iff s).2 h
      have hcast : -s = (m : ℤ) := by
        rw [hs']
        exact neg_neg (m : ℤ)
      exact (Int.even_coe_nat m).1 (by rwa [← hcast])

theorem delta_even_iff (a : Fin n → α) (p : Equiv.Perm (Fin n)) :
    Even (delta a p) ↔ Even (S a p) := by
  simpa [delta] using even_natAbs_iff (S a p)

end SwapDistance
