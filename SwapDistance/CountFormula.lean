/-
The count formula of fbs-gyro-pipeline `fbs_gyro/lock_cert.py` (`certify`, `n231`).

`certify` returns `n231 = C(n,3) - Σ_u C(s_u, 2)`, where `s_u` is the out-degree of `u` in the
lock tournament, and documents it as the number of 231 triples: positions `i < j < k` with
`σ k` dominating `σ i` and `σ j` incomparable to both (`n231_brute` counts exactly these).

* `card_cyclicTriples_add_sum_choose_outDeg`, `card_cyclicTriples_eq`: in any tournament on
  `Fin n` the number of cyclic 3-element subsets is `C(n,3) - Σ_u C(outDeg u, 2)`. A
  non-cyclic 3-set has exactly one vertex beating the other two, so the non-cyclic 3-sets are
  in bijection with the pairs `(u, P)`, `P` a 2-subset of `u`'s out-set.
* `card_sandwich231Triples`: for a strict partial order of locks, the 231 triples
  (`sandwich231Triples`, the position triples witnessing `Sandwich231`) are in bijection with
  the cyclic 3-sets of `lockTournament lock σ` via `(i, j, k) ↦ {σ i, σ j, σ k}`.
* `n231_count_formula`, `pareto_n231_count_formula`: the number of 231 triples is
  `C(n,3) - Σ_u C(outDeg u, 2)`, and it is `0` iff the out-degrees are `{0, …, n − 1}`.
-/

module

public import SwapDistance.OutDegree
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

/-! ### Cyclic triples of a tournament -/

section Tournament

variable (R : Fin n → Fin n → Prop) [DecidableRel R]

/-- The 3-element subsets of `Fin n` that carry a 3-cycle `a → b → c → a` of `R`. -/
def cyclicTriples : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, R a b ∧ R b c ∧ R c a

variable {R}

/-- **Cyclic triples of a tournament.** For a tournament `R` on `Fin n` (total on distinct
pairs and asymmetric, hence irreflexive), the cyclic 3-sets and the pairs `(u, {v, w})` with
`u → v`, `u → w` together number `C(n, 3)`. -/
theorem card_cyclicTriples_add_sum_choose_outDeg
    (htot : ∀ u v, u ≠ v → R u v ∨ R v u) (hasym : ∀ u v, R u v → ¬ R v u) :
    (cyclicTriples R).card + ∑ u, (outDeg R u).choose 2 = n.choose 3 := by
  have hirr : ∀ u, ¬ R u u := fun u h => hasym u u h h
  set out : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun v => R u v with hout
  have hsum : ∑ u, (outDeg R u).choose 2 =
      ((Finset.univ : Finset (Fin n)).sigma fun u => (out u).powersetCard 2).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_powersetCard]
    rfl
  -- the non-cyclic 3-sets are the sets `insert u P`
  have hnc : ((Finset.univ : Finset (Fin n)).sigma fun u => (out u).powersetCard 2).card =
      ((Finset.univ.powersetCard 3).filter fun t : Finset (Fin n) =>
        ¬ ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, R a b ∧ R b c ∧ R c a).card := by
    refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
    · rintro ⟨u, P⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
      obtain ⟨hPsub, hPcard⟩ := hp
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hPcard
      have huv : R u v := by simpa [hout] using hPsub (by simp : v ∈ ({v, w} : Finset _))
      have huw : R u w := by simpa [hout] using hPsub (by simp : w ∈ ({v, w} : Finset _))
      have hvu : ¬ R v u := hasym _ _ huv
      have hwu : ¬ R w u := hasym _ _ huw
      have hneu : u ≠ v := fun e => hirr u (e ▸ huv)
      have hnew : u ≠ w := fun e => hirr u (e ▸ huw)
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨Finset.card_eq_three.2 ⟨u, v, w, hneu, hnew, hvw, rfl⟩, ?_⟩
      rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> simp_all
    · rintro ⟨u, P⟩ hp ⟨u', P'⟩ hp' h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp hp'
      have hu : u ∉ P := fun hm => hirr u (by simpa [hout] using hp.1 hm)
      have hu' : u' ∉ P' := fun hm => hirr u' (by simpa [hout] using hp'.1 hm)
      simp only at h
      have huu : u = u' := by
        by_contra hne
        have h1 : u' ∈ P := by
          have : u' ∈ insert u P := h ▸ Finset.mem_insert_self u' P'
          rcases Finset.mem_insert.1 this with e | e
          · exact absurd e.symm hne
          · exact e
        have h2 : u ∈ P' := by
          have : u ∈ insert u' P' := h ▸ Finset.mem_insert_self u P
          rcases Finset.mem_insert.1 this with e | e
          · exact absurd e hne
          · exact e
        exact hasym _ _ (by simpa [hout] using hp.1 h1) (by simpa [hout] using hp'.1 h2)
      subst huu
      have hP : P = P' := by
        rw [← Finset.erase_insert hu, ← Finset.erase_insert hu', h]
      subst hP
      rfl
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
      obtain ⟨ht3, hncyc⟩ := ht
      have hsrc : ∃ u ∈ t, ∀ v ∈ t, v ≠ u → R u v := by
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 ht3
        rcases htot x y hxy with h1 | h1 <;> rcases htot x z hxz with h2 | h2 <;>
          rcases htot y z hyz with h3 | h3 <;>
          first
          | (refine ⟨x, by simp, ?_⟩; simp [*]; done)
          | (refine ⟨y, by simp, ?_⟩; simp [*]; done)
          | (refine ⟨z, by simp, ?_⟩; simp [*]; done)
          | exact (hncyc ⟨x, by simp, y, by simp, z, by simp, ‹_›, ‹_›, ‹_›⟩).elim
          | exact (hncyc ⟨x, by simp, z, by simp, y, by simp, ‹_›, ‹_›, ‹_›⟩).elim
      obtain ⟨u, hut, hu⟩ := hsrc
      refine ⟨⟨u, t.erase u⟩, ?_, Finset.insert_erase hut⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨fun v hv => ?_, by rw [Finset.card_erase_of_mem hut, ht3]⟩
      simp only [hout, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  rw [hsum, hnc, cyclicTriples, Finset.card_filter_add_card_filter_not,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Count formula for a tournament.** The number of cyclic 3-sets is
`C(n, 3) − Σ_u C(outDeg u, 2)`. -/
theorem card_cyclicTriples_eq
    (htot : ∀ u v, u ≠ v → R u v ∨ R v u) (hasym : ∀ u v, R u v → ¬ R v u) :
    (cyclicTriples R).card = n.choose 3 - ∑ u, (outDeg R u).choose 2 := by
  have := card_cyclicTriples_add_sum_choose_outDeg htot hasym
  omega

end Tournament

/-! ### 231 triples of the lock tournament -/

section Lock

variable (lock : Fin n → Fin n → Prop) [DecidableRel lock]

/-- The 231 triples of `σ` (`n231_brute` in `lock_cert.py`): positions `i < j < k` with
`σ k ≺ σ i` and `σ j` incomparable to both. These are the witnesses of `Sandwich231`. -/
def sandwich231Triples (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ lock (σ p.2.2) (σ p.1) ∧
    ¬ lock (σ p.1) (σ p.2.1) ∧ ¬ lock (σ p.2.1) (σ p.1) ∧
    ¬ lock (σ p.2.1) (σ p.2.2) ∧ ¬ lock (σ p.2.2) (σ p.2.1)

variable {lock}

theorem sandwich231_iff_nonempty (σ : Equiv.Perm (Fin n)) :
    Sandwich231 lock σ ↔ (sandwich231Triples lock σ).Nonempty := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨(i, j, k), by simpa [sandwich231Triples] using h⟩
  · rintro ⟨⟨i, j, k⟩, h⟩
    exact ⟨i, j, k, by simpa [sandwich231Triples] using h⟩

/-- A 3-cycle `a → b → c → a` of the lock tournament whose edge `c → a` is a lock is a 231
pattern at the positions of `a, b, c`. -/
lemma sandwich_of_cycle_lock (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) {σ : Equiv.Perm (Fin n)}
    {a b c : Fin n} (hab : lockTournament lock σ a b) (hbc : lockTournament lock σ b c)
    (hca : lock c a) :
    (σ.symm a, σ.symm b, σ.symm c) ∈ sandwich231Triples lock σ := by
  have hab' : ¬ lock a b ∧ ¬ lock b a ∧ σ.symm a < σ.symm b := by
    rcases hab with h | h
    · exfalso
      have hcb := htrans _ _ _ hca h
      rcases hbc with h' | ⟨-, h', -⟩
      · exact hirr c (htrans _ _ _ hcb h')
      · exact h' hcb
    · exact h
  have hbc' : ¬ lock b c ∧ ¬ lock c b ∧ σ.symm b < σ.symm c := by
    rcases hbc with h | h
    · exact absurd (htrans _ _ _ h hca) hab'.2.1
    · exact h
  simp only [sandwich231Triples, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.apply_symm_apply]
  exact ⟨hab'.2.2, hbc'.2.2, hca, hab'.1, hab'.2.1, hbc'.1, hbc'.2.1⟩

/-- Every 3-cycle of the lock tournament is a 231 triple, on the same three items. -/
lemma exists_sandwich_of_cycle (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) {σ : Equiv.Perm (Fin n)}
    {a b c : Fin n} (hab : lockTournament lock σ a b) (hbc : lockTournament lock σ b c)
    (hca : lockTournament lock σ c a) :
    ∃ p ∈ sandwich231Triples lock σ,
      ({σ p.1, σ p.2.1, σ p.2.2} : Finset (Fin n)) = {a, b, c} := by
  by_cases h1 : lock c a
  · exact ⟨_, sandwich_of_cycle_lock hirr htrans hab hbc h1, by simp⟩
  by_cases h2 : lock a b
  · refine ⟨_, sandwich_of_cycle_lock hirr htrans hbc hca h2, ?_⟩
    ext x
    simp only [Equiv.apply_symm_apply, Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases h3 : lock b c
  · refine ⟨_, sandwich_of_cycle_lock hirr htrans hca hab h3, ?_⟩
    ext x
    simp only [Equiv.apply_symm_apply, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exfalso
  rcases hab with h | ⟨-, -, hab⟩
  · exact h2 h
  rcases hbc with h | ⟨-, -, hbc⟩
  · exact h3 h
  rcases hca with h | ⟨-, -, hca⟩
  · exact h1 h
  exact lt_asymm (hab.trans hbc) hca

/-- **231 triples are the cyclic triples of the lock tournament.** For a strict partial order of
locks, `(i, j, k) ↦ {σ i, σ j, σ k}` is a bijection from the 231 triples onto the cyclic
3-sets of `lockTournament lock σ`. -/
theorem card_sandwich231Triples (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    (sandwich231Triples lock σ).card = (cyclicTriples (lockTournament lock σ)).card := by
  refine Finset.card_bij (fun p _ => {σ p.1, σ p.2.1, σ p.2.2}) ?_ ?_ ?_
  · rintro ⟨i, j, k⟩ hp
    have hp' := hp
    simp only [sandwich231Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    obtain ⟨hij, hjk, -⟩ := hp'
    simp only [cyclicTriples, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨Finset.card_eq_three.2 ⟨σ i, σ j, σ k, ?_, ?_, ?_, rfl⟩, ?_⟩
    · simpa using hij.ne
    · simpa using (hij.trans hjk).ne
    · simpa using hjk.ne
    · simp only [sandwich231Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hij, hjk, hki, hij', hji, hjk', hkj⟩ := hp
      exact ⟨σ i, by simp, σ j, by simp, σ k, by simp, Or.inr ⟨hij', hji, by simpa using hij⟩,
        Or.inr ⟨hjk', hkj, by simpa using hjk⟩, Or.inl hki⟩
  · rintro ⟨i, j, k⟩ hp ⟨i', j', k'⟩ hp' h
    simp only [sandwich231Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨hij, hjk, -⟩ := hp
    obtain ⟨hij2, hjk2, -⟩ := hp'
    have hi : σ i ∈ ({σ i', σ j', σ k'} : Finset (Fin n)) := h ▸ by simp
    have hj : σ j ∈ ({σ i', σ j', σ k'} : Finset (Fin n)) := h ▸ by simp
    have hk : σ k ∈ ({σ i', σ j', σ k'} : Finset (Fin n)) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq] at hi hj hk
    simp only [Prod.mk.injEq]
    simp only [Fin.ext_iff, Fin.lt_def] at *
    omega
  · intro t ht
    simp only [cyclicTriples, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at ht
    obtain ⟨ht3, a, ha, b, hb, c, hc, hab, hbc, hca⟩ := ht
    obtain ⟨p, hp, hpt⟩ := exists_sandwich_of_cycle hirr htrans hab hbc hca
    refine ⟨p, hp, ?_⟩
    rw [hpt]
    have hne : ∀ {x y}, lockTournament lock σ x y → x ≠ y := fun h e =>
      lockTournament_irrefl hirr σ _ (e ▸ h)
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [ht3, Finset.card_eq_three.2 ⟨a, b, c, hne hab, (hne hca).symm, hne hbc, rfl⟩]

/-- **The count formula of `lock_cert.certify`.** For a strict partial order of locks, the
number of 231 triples of `σ` is `C(n, 3) − Σ_u C(s_u, 2)`, `s_u` the out-degree of `u` in the
lock tournament (`n231 = n*(n-1)*(n-2)//6 - sum(s*(s-1)//2)`); with the sum on the left the
identity holds without truncated subtraction. -/
theorem n231_count_formula (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    (sandwich231Triples lock σ).card + ∑ u, (outDeg (lockTournament lock σ) u).choose 2 =
        n.choose 3 ∧
      (sandwich231Triples lock σ).card =
        n.choose 3 - ∑ u, (outDeg (lockTournament lock σ) u).choose 2 := by
  have htot : ∀ u v, u ≠ v → lockTournament lock σ u v ∨ lockTournament lock σ v u :=
    fun _ _ => lockTournament_total σ
  have hasym : ∀ u v, lockTournament lock σ u v → ¬ lockTournament lock σ v u :=
    fun _ _ => lockTournament_asymm hirr htrans σ
  rw [card_sandwich231Triples hirr htrans σ]
  exact ⟨card_cyclicTriples_add_sum_choose_outDeg htot hasym, card_cyclicTriples_eq htot hasym⟩

/-- The count vanishes exactly when the certificate holds: `n231 = 0` iff the out-degrees of the
lock tournament are `{0, …, n − 1}` (`certified == (n231 == 0)` in `test_lock_cert.py`). -/
theorem n231_eq_zero_iff_outDeg (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    (sandwich231Triples lock σ).card = 0 ↔
      Finset.univ.val.map (outDeg (lockTournament lock σ)) = Multiset.range n := by
  rw [← not_sandwich231_iff_outDeg hirr htrans σ, sandwich231_iff_nonempty,
    Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]

end Lock

/-! ### Point sets -/

section Pareto

variable {d : ℕ} {α : Type*} [LinearOrder α] (pts : Fin n → Fin d → α)

/-- **Count formula for a point set**, the setting of `lock_cert.py`: with Pareto dominance
(lower is better, identical points incomparable) as the locks, the number of 231 triples is
`C(n, 3) − Σ_u C(s_u, 2)`, and it is `0` iff the out-degrees are `{0, …, n − 1}`. -/
theorem pareto_n231_count_formula (σ : Equiv.Perm (Fin n)) :
    (sandwich231Triples (domLock pts) σ).card =
        n.choose 3 - ∑ u, (outDeg (lockTournament (domLock pts) σ) u).choose 2 ∧
      ((sandwich231Triples (domLock pts) σ).card = 0 ↔
        Finset.univ.val.map (outDeg (lockTournament (domLock pts) σ)) = Multiset.range n) :=
  ⟨(n231_count_formula (domLock_irrefl pts) (domLock_trans pts) σ).2,
    n231_eq_zero_iff_outDeg (domLock_irrefl pts) (domLock_trans pts) σ⟩

end Pareto


/-! ### Checks: `test_canonical_231` of `test_lock_cert.py` -/

-- `X = [[0, 0], [1, 1], [2, -1]]` (item 0 dominates item 1, item 2 incomparable to both).
-- `σ = 231` (`[1, 2, 0]`) has `n231 = 1` by both counts; the identity has `n231 = 0`.
example : (sandwich231Triples (domLock (![![0, 0], ![1, 1], ![2, -1]] : Fin 3 → Fin 2 → ℤ))
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩).card = 1 := by decide

example : (3 : ℕ).choose 3 - ∑ u, (outDeg (lockTournament
    (domLock (![![0, 0], ![1, 1], ![2, -1]] : Fin 3 → Fin 2 → ℤ))
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩) u).choose 2 = 1 := by decide

example : (sandwich231Triples (domLock (![![0, 0], ![1, 1], ![2, -1]] : Fin 3 → Fin 2 → ℤ))
    1).card = 0 := by decide

-- Every ranking of the same three points: the count and the formula agree.
example : ∀ σ : Equiv.Perm (Fin 3),
    (sandwich231Triples (domLock (![![0, 0], ![1, 1], ![2, -1]] : Fin 3 → Fin 2 → ℤ)) σ).card =
      (3 : ℕ).choose 3 - ∑ u, (outDeg (lockTournament
        (domLock (![![0, 0], ![1, 1], ![2, -1]] : Fin 3 → Fin 2 → ℤ)) σ) u).choose 2 := by
  decide

end SwapDistance
