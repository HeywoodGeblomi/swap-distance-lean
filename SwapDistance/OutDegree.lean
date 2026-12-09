/-
The tournament out-degree certificate for 231 sandwiches (fbs-gyro-pipeline
`fbs_gyro/lock_cert.py`, `certify`; merged in PR #14, `a3ea0d7`).

For locks `lock` (`u ≺_P v`, for points: `u` dominates `v`) and a ranking `σ`, the tournament
`T` on `Fin n` orients a comparable pair along the lock and an incomparable pair as `σ` orders
it. This is `scores_brute`: `T = D | (inc & pos[u] < pos[v])`.

* Landau's transitive case (`tournament_trans_iff_scores`). A tournament is transitive iff
  its out-degrees, as a multiset, are `{0, 1, …, n − 1}`; then `u → v` iff `v` has the
  smaller out-degree.
* Cyclic triples are 231 sandwiches (`lockTournament_trans_iff_not_sandwich231`). For a strict
  partial order of locks, `T` is `σ`'s order with every broken lock repaired (`repairRel`),
  and it is transitive iff `σ` has no 231 sandwich.
* The certificate (`not_sandwich231_iff_outDeg`, `outDeg_cert_LP_distance`). No 231 sandwich
  iff the sorted out-degrees of `T` are exactly `0, 1, …, n − 1`; when they are,
  `d(σ, L(P)) = BrokenLocks(σ)`. `pareto_outDeg_cert` is the same statement for Pareto
  dominance on a point set, the setting of `lock_cert.py`.
-/

module

public import SwapDistance.Pareto

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

/-! ### Out-degrees and Landau's transitive case -/

section Landau

variable (R : Fin n → Fin n → Prop) [DecidableRel R]

/-- Out-degree (score) of `u` in the relation `R`: the number of `v` with `R u v`. -/
def outDeg (u : Fin n) : ℕ :=
  (Finset.univ.filter fun v => R u v).card

variable {R}

lemma outDeg_lt (hirr : ∀ u, ¬ R u u) (u : Fin n) : outDeg R u < n := by
  have h : (Finset.univ.filter fun v => R u v).card < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨u, Finset.mem_univ _, hirr u⟩)
  simpa [outDeg] using h

/-- In a transitive irreflexive relation, `R u v` makes `v`'s out-set a strict subset of `u`'s. -/
lemma outDeg_lt_of_rel (hirr : ∀ u, ¬ R u u) (htr : ∀ u v w, R u v → R v w → R u w)
    {u v : Fin n} (h : R u v) : outDeg R v < outDeg R u := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨v, ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact htr _ _ _ h hw
  · simpa using h
  · simpa using hirr v

/-- Out-degrees in `0..n-1` form the multiset `{0, …, n − 1}` iff they are pairwise distinct. -/
lemma outDeg_multiset_eq_range_iff (hirr : ∀ u, ¬ R u u) :
    (Finset.univ.val.map (outDeg R)) = Multiset.range n ↔ Function.Injective (outDeg R) := by
  constructor
  · intro h x y hxy
    have hnd : (Finset.univ.val.map (outDeg R)).Nodup := h ▸ Multiset.nodup_range n
    exact Multiset.inj_on_of_nodup_map hnd x (Finset.mem_univ x) y (Finset.mem_univ y) hxy
  · intro hinj
    have himg : Finset.univ.image (outDeg R) = Finset.range n := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
        exact Finset.mem_range.2 (outDeg_lt hirr u)
      · rw [Finset.card_image_of_injective _ hinj]
        simp
    rw [← Finset.image_val_of_injOn (fun x _ y _ h => hinj h), himg, Finset.range_val]

/-- With pairwise distinct out-degrees, `{v | outDeg v < s}` has exactly `s` elements for
`s < n`. -/
lemma card_outDeg_lt (hirr : ∀ u, ¬ R u u) (hinj : Function.Injective (outDeg R)) {s : ℕ}
    (hs : s ≤ n) : (Finset.univ.filter fun v => outDeg R v < s).card = s := by
  have himg : Finset.univ.image (outDeg R) = Finset.range n := by
    have h := (outDeg_multiset_eq_range_iff hirr).2 hinj
    ext t
    rw [Finset.mem_image, Finset.mem_range, ← Multiset.mem_range, ← h]
    simp
  have : (Finset.univ.filter fun v => outDeg R v < s).image (outDeg R) = Finset.range s := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro ht
      have : t ∈ Finset.univ.image (outDeg R) := himg ▸ Finset.mem_range.2 (by omega)
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨v, ht, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj]
  rw [this, Finset.card_range]

/-- Distinct out-degrees in a tournament force `R u v ↔ outDeg v < outDeg u`. -/
lemma rel_iff_outDeg_lt_of_injective (hirr : ∀ u, ¬ R u u)
    (htot : ∀ u v, u ≠ v → R u v ∨ R v u)
    (hinj : Function.Injective (outDeg R)) (u v : Fin n) :
    R u v ↔ outDeg R v < outDeg R u := by
  suffices key : ∀ s, ∀ u, outDeg R u = s → ∀ v, (R u v ↔ outDeg R v < s) from
    key _ u rfl v
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro u hu
    let A := Finset.univ.filter fun v => outDeg R v < s
    have hsub : A ⊆ Finset.univ.filter fun v => R u v := by
      intro v hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hne : u ≠ v := fun e => by subst e; omega
      rcases htot u v hne with h | h
      · exact h
      · exact absurd ((ih _ hv v rfl u).1 h) (by omega)
    have hcard : (Finset.univ.filter fun v => R u v).card ≤ A.card := by
      have : (Finset.univ.filter fun v => R u v).card = s := hu
      rw [this, card_outDeg_lt hirr hinj (hu ▸ (outDeg_lt hirr u).le)]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro v
    have := congrArg (v ∈ ·) heq
    simpa [A] using this.symm

/-- **Landau, transitive case.** A tournament is transitive iff its out-degrees are
`{0, 1, …, n − 1}`. Only irreflexivity and totality on distinct pairs are used; asymmetry
follows from either side. -/
theorem tournament_trans_iff_scores (hirr : ∀ u, ¬ R u u)
    (htot : ∀ u v, u ≠ v → R u v ∨ R v u) :
    (∀ u v w, R u v → R v w → R u w) ↔
      Finset.univ.val.map (outDeg R) = Multiset.range n := by
  rw [outDeg_multiset_eq_range_iff hirr]
  constructor
  · intro htr x y hxy
    by_contra hne
    rcases htot x y hne with h | h
    · exact absurd hxy (outDeg_lt_of_rel hirr htr h).ne'
    · exact absurd hxy (outDeg_lt_of_rel hirr htr h).ne
  · intro hinj u v w h1 h2
    have := rel_iff_outDeg_lt_of_injective hirr htot hinj
    exact (this u w).2 (((this v w).1 h2).trans ((this u v).1 h1))

end Landau

/-! ### The lock tournament -/

/-- The tournament of `lock_cert.py`: a comparable pair is oriented along the lock
(dominator first), an incomparable pair as `σ` orders it. -/
def lockTournament (lock : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    Prop :=
  lock u v ∨ (¬ lock u v ∧ ¬ lock v u ∧ σ.symm u < σ.symm v)

instance (lock : Fin n → Fin n → Prop) [DecidableRel lock] (σ : Equiv.Perm (Fin n)) :
    DecidableRel (lockTournament lock σ) := fun u v => by
  unfold lockTournament
  infer_instance

section LockTournament

variable {lock : Fin n → Fin n → Prop}

/-- For a strict partial order, the lock tournament is `σ`'s order with every broken lock
repaired. -/
theorem lockTournament_iff_repairRel (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n))
    (u v : Fin n) : lockTournament lock σ u v ↔ repairRel lock σ u v := by
  have hasym : ∀ a b, lock a b → ¬ lock b a := fun a b h h' => hirr a (htrans _ _ _ h h')
  unfold lockTournament repairRel
  by_cases huv : u = v
  · subst huv
    simp [hirr]
  have hne : σ.symm u ≠ σ.symm v := fun e => huv (σ.symm.injective e)
  by_cases h1 : lock u v
  · have h2 := hasym _ _ h1
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨fun _ => Or.inl ⟨h, h2⟩, fun _ => Or.inl h1⟩
    · exact ⟨fun _ => Or.inr ⟨h, h1⟩, fun _ => Or.inl h1⟩
  · by_cases h2 : lock v u
    · constructor
      · rintro (h | ⟨-, h, -⟩) <;> contradiction
      · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> contradiction
    · constructor
      · rintro (h | ⟨-, -, h⟩)
        · contradiction
        · exact Or.inl ⟨h, h2⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact Or.inr ⟨h1, h2, h⟩
        · contradiction

theorem lockTournament_irrefl (hirr : ∀ u, ¬ lock u u) (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    ¬ lockTournament lock σ u u := by
  rintro (h | ⟨-, -, h⟩)
  · exact hirr u h
  · exact lt_irrefl _ h

theorem lockTournament_asymm (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n))
    {u v : Fin n} (h : lockTournament lock σ u v) : ¬ lockTournament lock σ v u := by
  rintro (h' | ⟨h1', h2', h'⟩) <;> rcases h with h | ⟨h1, h2, h⟩
  · exact hirr _ (htrans _ _ _ h h')
  · exact h2 h'
  · exact h2' h
  · exact lt_asymm h h'

theorem lockTournament_total (σ : Equiv.Perm (Fin n)) {u v : Fin n} (huv : u ≠ v) :
    lockTournament lock σ u v ∨ lockTournament lock σ v u := by
  unfold lockTournament
  by_cases h1 : lock u v
  · exact Or.inl (Or.inl h1)
  by_cases h2 : lock v u
  · exact Or.inr (Or.inl h2)
  rcases lt_or_gt_of_ne (fun e => huv (σ.symm.injective e)) with h | h
  · exact Or.inl (Or.inr ⟨h1, h2, h⟩)
  · exact Or.inr (Or.inr ⟨h2, h1, h⟩)

/-- A 231 sandwich at positions `i < j < k` is the 3-cycle `σ i → σ j → σ k → σ i`. -/
theorem lockTournament_cycle_of_sandwich231 {σ : Equiv.Perm (Fin n)}
    (hs : Sandwich231 lock σ) :
    ∃ a b c, lockTournament lock σ a b ∧ lockTournament lock σ b c ∧
      lockTournament lock σ c a := by
  obtain ⟨i, j, k, hij, hjk, hki, hij', hji, hjk', hkj⟩ := hs
  exact ⟨σ i, σ j, σ k, Or.inr ⟨hij', hji, by simpa using hij⟩,
    Or.inr ⟨hjk', hkj, by simpa using hjk⟩, Or.inl hki⟩

/-- **Cyclic triples are 231 sandwiches.** For a strict partial order of locks, the lock
tournament is transitive iff `σ` has no 231 sandwich. -/
theorem lockTournament_trans_iff_not_sandwich231 [DecidableRel lock]
    (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    (∀ u v w, lockTournament lock σ u v → lockTournament lock σ v w →
      lockTournament lock σ u w) ↔ ¬ Sandwich231 lock σ := by
  constructor
  · intro htr hs
    obtain ⟨a, b, c, hab, hbc, hca⟩ := lockTournament_cycle_of_sandwich231 hs
    exact lockTournament_irrefl hirr σ a (htr _ _ _ (htr _ _ _ hab hbc) hca)
  · intro hns u v w h1 h2
    rw [lockTournament_iff_repairRel hirr htrans] at *
    exact repairRel_trans htrans (no_sandwich_items (lock := lock) hns) h1 h2

/-! ### The certificate -/

variable [DecidableRel lock]

/-- **Out-degree certificate.** For a strict partial order of locks, `σ` has no 231 sandwich
iff the out-degrees of the lock tournament are exactly `{0, 1, …, n − 1}` as a multiset
(`np.sort(scores) == np.arange(n)` in `lock_cert.certify`). -/
theorem not_sandwich231_iff_outDeg (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    ¬ Sandwich231 lock σ ↔
      Finset.univ.val.map (outDeg (lockTournament lock σ)) = Multiset.range n := by
  rw [← lockTournament_trans_iff_not_sandwich231 hirr htrans σ]
  exact tournament_trans_iff_scores (lockTournament_irrefl hirr σ)
    (fun _ _ => lockTournament_total σ)

/-- The certificate with the scores sorted, literally `sorted(scores) == [0, …, n − 1]`. -/
theorem not_sandwich231_iff_sorted_outDeg (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) :
    ¬ Sandwich231 lock σ ↔
      (Finset.univ.val.map (outDeg (lockTournament lock σ))).sort = List.range n := by
  rw [not_sandwich231_iff_outDeg hirr htrans σ]
  constructor
  · intro h
    rw [h, Multiset.range, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (List.pairwise_lt_range.imp le_of_lt)
  · intro h
    rw [← Multiset.sort_eq (Finset.univ.val.map (outDeg (lockTournament lock σ))) (· ≤ ·), h,
      Multiset.range]

/-- **Certified distance.** For a strict partial order of locks and `m = d(σ, L(P))`: if the
lock tournament's out-degrees are `{0, …, n − 1}`, then `m = BrokenLocks(σ)`; otherwise
`m > BrokenLocks(σ)`. -/
theorem outDeg_cert_LP_distance (hirr : ∀ u, ¬ lock u u)
    (htrans : ∀ u v w, lock u v → lock v w → lock u w) (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (hm : IsLeast {k | ∃ τ, LinExt lock τ ∧ kdist σ τ = k} m) :
    (Finset.univ.val.map (outDeg (lockTournament lock σ)) = Multiset.range n ↔
      m = (brokenLocks lock σ).card) := by
  have h := LP_distance_gt_broken_iff_sandwich231 hirr htrans σ hm
  rw [← not_sandwich231_iff_outDeg hirr htrans σ]
  constructor
  · exact h.2
  · intro he hs
    exact absurd (h.1.2 hs) (by omega)

end LockTournament

/-! ### Point sets (the setting of `lock_cert.py`) -/

section Pareto

variable {d : ℕ} {α : Type*} [LinearOrder α] (pts : Fin n → Fin d → α)

/-- **Out-degree certificate for a point set.** With Pareto dominance (lower is better,
identical points incomparable) as the locks: no 231 pattern iff the dominance/`σ`
tournament's out-degrees are `{0, …, n − 1}`, and then `d(σ, L(P)) = BrokenLocks(σ)`;
when they are not, `d(σ, L(P)) > BrokenLocks(σ)`. -/
theorem pareto_outDeg_cert (σ : Equiv.Perm (Fin n)) :
    (¬ Sandwich231 (domLock pts) σ ↔
      Finset.univ.val.map (outDeg (lockTournament (domLock pts) σ)) = Multiset.range n) ∧
    ∃ m, IsLeast {k | ∃ τ, LinExt (domLock pts) τ ∧ kdist σ τ = k} m ∧
      (Finset.univ.val.map (outDeg (lockTournament (domLock pts) σ)) = Multiset.range n ↔
        m = (brokenLocks (domLock pts) σ).card) := by
  obtain ⟨m, hm, -⟩ := pareto_tax_pos_iff_sandwich231 pts σ
  exact ⟨not_sandwich231_iff_outDeg (domLock_irrefl pts) (domLock_trans pts) σ,
    m, hm, outDeg_cert_LP_distance (domLock_irrefl pts) (domLock_trans pts) σ hm⟩

end Pareto

end SwapDistance
