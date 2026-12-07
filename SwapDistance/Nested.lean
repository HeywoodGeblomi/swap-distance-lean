/-
Nested gates and certified projections (local formalization of `lp-geometry` findings 1–2).

* Theorem 1 (`nested_gated_iff`). For strict partial orders `P ⊆ Q` on `Fin n`, `L(Q)` is
  gated in `(L(P), d)` iff there is no triple `u ≺_Q v` with `u ∥_P v` and a `w` that is
  `Q`-incomparable to both. When it holds, the gate of `σ ∈ L(P)` is the repair of `σ` to `Q`
  (`Q`'s order on `Q`-comparable pairs, `σ`'s order on the rest). Corollaries: `L(Q)` is
  gated in `S_n` iff `Q` is a weak order, and `T_layers` and `T_front ∩ L(P)` are gated
  in `L(P)`. This characterization was not found in the sources checked.
* Theorem 3 (`certified_projections`). If `σ` has no 231 sandwich for `P`, the nearest point
  of `L(P)` to `σ` is unique (the repair of `σ`), lies between `σ` and the layer gate of `σ`,
  has the same layer gate as `σ`, and its front gate is the unique nearest point of
  `T_front ∩ L(P)` to `σ`, with the nearest point of `L(P)` between them, and the front gate
  of `τs` is also the gate and unique nearest point of `T_front ∩ L(P)` for `τs`.
-/

module

public import SwapDistance.Pareto

@[expose] public section

namespace SwapDistance

variable {n : ℕ}

/-! ### Tools -/

/-- Two rankings with the same relative order on every pair are equal. -/
theorem eq_of_symm_lt_iff {p q : Equiv.Perm (Fin n)}
    (h : ∀ x y, p.symm x < p.symm y ↔ q.symm x < q.symm y) : p = q := by
  apply kdist_eq_zero_iff.mp
  rw [kdist, Finset.card_eq_zero, disagree, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ - ⟨h1, h2⟩
  exact lt_asymm ((h x y).1 h1) h2

/-- `L(B)` is gated in `A`: every `σ ∈ A` has some `π ∈ B` with
`d(σ, τ) = d(σ, π) + d(π, τ)` for all `τ ∈ B`. -/
def GatedIn (A B : Equiv.Perm (Fin n) → Prop) : Prop :=
  ∀ σ, A σ → ∃ π, B π ∧ ∀ τ, B τ → kdist σ τ = kdist σ π + kdist π τ

section Ext

variable {R : Fin n → Fin n → Prop} [DecidableRel R]

variable (R) in
/-- Number of `R`-predecessors. -/
def predCount (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y => R y x).card

lemma predCount_layerCompat (hirr : ∀ u, ¬ R u u)
    (htrans : ∀ u v w, R u v → R v w → R u w) : LayerCompat R (predCount R) := by
  intro u v huv
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨u, by simpa using huv, by simpa using hirr u⟩
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact htrans _ _ _ hw huv

/-- A strict partial order has a linear extension. -/
theorem exists_linExt (hirr : ∀ u, ¬ R u u) (htrans : ∀ u v w, R u v → R v w → R u w) :
    ∃ τ, LinExt R τ :=
  ⟨gate (predCount R) 1, inTier_linExt (predCount_layerCompat hirr htrans) (gate_inTier _ _)⟩

variable (R) in
/-- Three-block key: the down-set of `a`, then the down-set of `b`, then the rest. -/
def blockKey (a b z : Fin n) : ℕ :=
  if z = a ∨ R z a then 0 else if z = b ∨ R z b then 1 else 2

lemma blockKey_mono (htrans : ∀ u v w, R u v → R v w → R u w) (a b : Fin n) :
    ∀ x y, R x y → blockKey R a b x ≤ blockKey R a b y := by
  intro x y hxy
  unfold blockKey
  by_cases hy : y = a ∨ R y a
  · have hx : x = a ∨ R x a :=
      Or.inr (hy.elim (fun h => h ▸ hxy) (htrans _ _ _ hxy))
    simp only [hx, hy, ↓reduceIte, le_refl]
  · by_cases hy' : y = b ∨ R y b
    · have hx : x = b ∨ R x b :=
        Or.inr (hy'.elim (fun h => h ▸ hxy) (htrans _ _ _ hxy))
      simp only [hy, hy', hx, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hy, hy', ↓reduceIte]
      split_ifs <;> omega

/-- A linear extension that puts the three blocks of `blockKey` in order. -/
theorem exists_linExt_blocks (hirr : ∀ u, ¬ R u u)
    (htrans : ∀ u v w, R u v → R v w → R u w) (a b : Fin n) :
    ∃ ρ, LinExt R ρ ∧ ∀ x y, blockKey R a b x < blockKey R a b y → ρ.symm x < ρ.symm y := by
  obtain ⟨ρ0, h0⟩ := exists_linExt hirr htrans
  refine ⟨gate (blockKey R a b) ρ0, gate_linExt (blockKey_mono htrans a b) h0, fun x y h => ?_⟩
  rw [gate_lt_iff]
  exact Or.inl h

/-- Two `R`-incomparable items can be put in either order by a linear extension. -/
theorem exists_linExt_before (hirr : ∀ u, ¬ R u u)
    (htrans : ∀ u v w, R u v → R v w → R u w) {x y : Fin n} (hne : x ≠ y) (hyx : ¬ R y x) :
    ∃ ρ, LinExt R ρ ∧ ρ.symm x < ρ.symm y := by
  obtain ⟨ρ, hρ, hkey⟩ := exists_linExt_blocks hirr htrans x x
  refine ⟨ρ, hρ, hkey x y ?_⟩
  have hy : ¬ (y = x ∨ R y x) := by
    rintro (h | h)
    · exact hne h.symm
    · exact hyx h
  simp [blockKey, hy]

/-- Three items with `b`, `c` outside the down-set of `a` and `c` outside that of `b` can
be put in the order `a, b, c` by a linear extension. -/
theorem exists_linExt_chain3 (hirr : ∀ u, ¬ R u u)
    (htrans : ∀ u v w, R u v → R v w → R u w) {a b c : Fin n}
    (hba : ¬ (b = a ∨ R b a)) (hca : ¬ (c = a ∨ R c a)) (hcb : ¬ (c = b ∨ R c b)) :
    ∃ ρ, LinExt R ρ ∧ ρ.symm a < ρ.symm b ∧ ρ.symm b < ρ.symm c := by
  obtain ⟨ρ, hρ, hkey⟩ := exists_linExt_blocks hirr htrans a b
  have ka : blockKey R a b a = 0 := by simp [blockKey]
  have kb : blockKey R a b b = 1 := by simp [blockKey, hba]
  have kc : blockKey R a b c = 2 := by simp [blockKey, hca, hcb]
  exact ⟨ρ, hρ, hkey a b (by omega), hkey b c (by omega)⟩

/-! ### Repair to a lock relation -/

/-- With no 231 sandwich, a ranking with exactly the repaired order exists. -/
theorem exists_repair_perm (htrans : ∀ u v w, R u v → R v w → R u w)
    {σ : Equiv.Perm (Fin n)} (hns : ¬ Sandwich231 R σ) :
    ∃ τ : Equiv.Perm (Fin n), ∀ x y, τ.symm x < τ.symm y ↔ repairRel R σ x y := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective (repairRank R σ)
    (Finite.injective_iff_bijective.mp (repairRank_injective htrans hns))
  exact ⟨e.symm, fun x y => by simpa [e] using repairRank_lt_iff htrans hns x y⟩

/-- A linear extension at distance `BrokenLocks(σ)` from `σ` has exactly the repaired order. -/
theorem repair_order_of_kdist_eq_broken {σ π : Equiv.Perm (Fin n)} (hπ : LinExt R π)
    (hk : kdist σ π = (brokenLocks R σ).card) :
    ∀ x y, π.symm x < π.symm y ↔ repairRel R σ x y := by
  have heq : (brokenLocks R σ).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding =
      disagree σ π :=
    Finset.eq_of_subset_of_card_le (broken_map_subset_disagree σ hπ)
      (le_of_eq (by rw [card_map_prodComm, ← hk, kdist]))
  intro x y
  unfold repairRel
  constructor
  · intro h
    rcases lt_or_gt_of_ne (symm_ne_of_lt (π := σ) h) with hs | hs
    · exact Or.inl ⟨hs, fun hyx => lt_asymm h (hπ y x hyx)⟩
    · have hm : (y, x) ∈ disagree σ π := mem_disagree.mpr ⟨hs, h⟩
      rw [← heq, mem_broken_map] at hm
      exact Or.inr ⟨hs, hm.1⟩
  · rintro (⟨hs, hyx⟩ | ⟨-, hxy⟩)
    · by_contra hp
      have hpl : π.symm y < π.symm x :=
        lt_of_le_of_ne (not_lt.mp hp) (symm_ne_of_lt (π := π) hs).symm
      have hm : (x, y) ∈ disagree σ π := mem_disagree.mpr ⟨hs, hpl⟩
      rw [← heq, mem_broken_map] at hm
      exact hyx hm.1
    · exact hπ x y hxy

/-- A linear extension at distance `BrokenLocks(σ)` lies between `σ` and every linear
extension. -/
theorem between_of_kdist_eq_broken {σ π : Equiv.Perm (Fin n)} (hπ : LinExt R π)
    (hk : kdist σ π = (brokenLocks R σ).card) {τ : Equiv.Perm (Fin n)} (hτ : LinExt R τ) :
    Between σ π τ := by
  intro x y hs ht
  rw [repair_order_of_kdist_eq_broken hπ hk]
  exact Or.inl ⟨hs, fun hyx => lt_asymm ht (hτ y x hyx)⟩

/-- A gate of `L(R)` for `σ` is at most `BrokenLocks(σ)` away from `σ`. -/
theorem kdist_le_broken_of_gate (hirr : ∀ u, ¬ R u u)
    (htrans : ∀ u v w, R u v → R v w → R u w) {σ π : Equiv.Perm (Fin n)}
    (hg : ∀ ρ, LinExt R ρ → kdist σ ρ = kdist σ π + kdist π ρ) :
    kdist σ π ≤ (brokenLocks R σ).card := by
  rw [← card_map_prodComm (brokenLocks R σ), kdist]
  apply Finset.card_le_card
  rintro ⟨x, y⟩ hm
  rw [mem_disagree] at hm
  rw [mem_broken_map]
  by_cases hyx : R y x
  · exact ⟨hyx, hm.1⟩
  · exfalso
    have hne : x ≠ y := fun e => by
      subst e
      exact lt_irrefl _ hm.1
    obtain ⟨ρ, hρ, hρxy⟩ := exists_linExt_before hirr htrans hne hyx
    have hb := between_of_kdist_add (hg ρ hρ).symm
    exact lt_asymm hm.2 (hb x y hm.1 hρxy)

end Ext

/-! ### Theorem 1: nested gates -/

/-- A new relation of `Q` with a third element `Q`-incomparable to both ends:
`u ≺_Q v`, `u ∥_P v`, `w ∥_Q u`, `w ∥_Q v`. -/
def NewTriple (P Q : Fin n → Fin n → Prop) : Prop :=
  ∃ u v w, Q u v ∧ ¬ P u v ∧ ¬ P v u ∧ ¬ Q w u ∧ ¬ Q u w ∧ ¬ Q w v ∧ ¬ Q v w

section Nested

variable {P Q : Fin n → Fin n → Prop} [DecidableRel P] [DecidableRel Q]

omit [DecidableRel P] [DecidableRel Q] in
/-- Without a new triple, no linear extension of `P` has a 231 sandwich for `Q`. -/
lemma no_sandwich_of_no_newTriple (hQirr : ∀ u, ¬ Q u u)
    (hQtrans : ∀ u v w, Q u v → Q v w → Q u w) (hPQ : ∀ u v, P u v → Q u v)
    (hno : ¬ NewTriple P Q) {σ : Equiv.Perm (Fin n)} (hσ : LinExt P σ) :
    ¬ Sandwich231 Q σ := by
  rintro ⟨i, j, k, hij, hjk, hki, hij', hji', hjk', hkj'⟩
  apply hno
  refine ⟨σ k, σ i, σ j, hki, fun h => ?_, fun h => ?_, hjk', hkj', hji', hij'⟩
  · have := hσ _ _ h
    simp only [Equiv.symm_apply_apply] at this
    exact lt_asymm this (hij.trans hjk)
  · exact hQirr _ (hQtrans _ _ _ (hPQ _ _ h) hki)

omit [DecidableRel P] in
/-- **Theorem 1, (⇐) with the gate.** If `Q ⊇ P` is a strict partial order and there is
no new triple, every `σ ∈ L(P)` has a gate in `L(Q)`: the repair of `σ` to `Q`, at
distance `BrokenLocks_Q(σ)`. No order axioms on `P` are needed for this direction. -/
theorem nested_gate_repair (hQirr : ∀ u, ¬ Q u u)
    (hQtrans : ∀ u v w, Q u v → Q v w → Q u w) (hPQ : ∀ u v, P u v → Q u v)
    (hno : ¬ NewTriple P Q) {σ : Equiv.Perm (Fin n)} (hσ : LinExt P σ) :
    ∃ π, LinExt Q π ∧ LinExt P π ∧ (∀ x y, π.symm x < π.symm y ↔ repairRel Q σ x y) ∧
      kdist σ π = (brokenLocks Q σ).card ∧
      ∀ τ, LinExt Q τ → kdist σ τ = kdist σ π + kdist π τ := by
  have hns := no_sandwich_of_no_newTriple hQirr hQtrans hPQ hno hσ
  obtain ⟨π, hπQ, hk⟩ := tax_zero_of_no_sandwich231 hQirr hQtrans hns
  refine ⟨π, hπQ, fun u v h => hπQ u v (hPQ u v h), repair_order_of_kdist_eq_broken hπQ hk, hk,
    fun τ hτ => (kdist_add_of_between (between_of_kdist_eq_broken hπQ hk hτ)).symm⟩

/-- **Theorem 1, (⇒).** A new triple makes `L(Q)` not gated in `L(P)`. -/
theorem not_gatedIn_of_newTriple (hPirr : ∀ u, ¬ P u u)
    (hPtrans : ∀ u v w, P u v → P v w → P u w) (hQirr : ∀ u, ¬ Q u u)
    (hQtrans : ∀ u v w, Q u v → Q v w → Q u w) (hPQ : ∀ u v, P u v → Q u v)
    (ht : NewTriple P Q) : ¬ GatedIn (LinExt P) (LinExt Q) := by
  obtain ⟨u, v, w, huv, npuv, -, nwu, nuw, nwv, nvw⟩ := ht
  have h1 : ¬ (w = v ∨ P w v) := by
    rintro (h | h)
    · subst h
      exact nuw huv
    · exact nwv (hPQ _ _ h)
  have h2 : ¬ (u = v ∨ P u v) := by
    rintro (h | h)
    · subst h
      exact hQirr _ huv
    · exact npuv h
  have h3 : ¬ (u = w ∨ P u w) := by
    rintro (h | h)
    · subst h
      exact nwv huv
    · exact nuw (hPQ _ _ h)
  obtain ⟨τ, hτ, hvw, hwu⟩ := exists_linExt_chain3 hPirr hPtrans h1 h2 h3
  have hs : Sandwich231 Q τ :=
    ⟨τ.symm v, τ.symm w, τ.symm u, hvw, hwu, by simpa using huv, by simpa using nvw,
      by simpa using nwv, by simpa using nwu, by simpa using nuw⟩
  intro hg
  obtain ⟨π, hπ, hgπ⟩ := hg τ hτ
  have hle := kdist_le_broken_of_gate hQirr hQtrans hgπ
  have hlt := tax_pos_of_sandwich231 hs hπ
  omega

/-- **Theorem 1 (nested gates).** For strict partial orders `P ⊆ Q`, `L(Q)` is gated in
`L(P)` iff there is no new triple. -/
theorem nested_gated_iff (hPirr : ∀ u, ¬ P u u) (hPtrans : ∀ u v w, P u v → P v w → P u w)
    (hQirr : ∀ u, ¬ Q u u) (hQtrans : ∀ u v w, Q u v → Q v w → Q u w)
    (hPQ : ∀ u v, P u v → Q u v) :
    GatedIn (LinExt P) (LinExt Q) ↔ ¬ NewTriple P Q := by
  constructor
  · intro hg ht
    exact not_gatedIn_of_newTriple hPirr hPtrans hQirr hQtrans hPQ ht hg
  · intro hno σ hσ
    obtain ⟨π, hπ, -, -, -, hgate⟩ := nested_gate_repair hQirr hQtrans hPQ hno hσ
    exact ⟨π, hπ, hgate⟩

end Nested

/-! ### Corollaries -/

/-- `Q` is a weak order: `u ≺ v` puts every `w` above `u` or below `v` ((2+1)-free). -/
def IsWeakOrderRel (Q : Fin n → Fin n → Prop) : Prop :=
  ∀ u v w, Q u v → Q u w ∨ Q w v

/-- **Corollary.** `L(Q)` is gated in `S_n` iff `Q` is a weak order. -/
theorem gated_in_Sn_iff_weakOrder {Q : Fin n → Fin n → Prop} [DecidableRel Q]
    (hQirr : ∀ u, ¬ Q u u) (hQtrans : ∀ u v w, Q u v → Q v w → Q u w) :
    GatedIn (fun _ => True) (LinExt Q) ↔ IsWeakOrderRel Q := by
  have hL : LinExt (fun _ _ : Fin n => False) = fun _ => True := by
    funext σ
    simp [LinExt]
  have h := nested_gated_iff (P := fun _ _ : Fin n => False) (Q := Q) (fun _ h => h)
    (fun _ _ _ h _ => h) hQirr hQtrans (fun _ _ h => h.elim)
  rw [hL] at h
  rw [h]
  constructor
  · intro hno u v w huv
    by_contra hw
    simp only [not_or] at hw
    exact hno ⟨u, v, w, huv, id, id, fun hwu => hw.2 (hQtrans _ _ _ hwu huv), hw.1, hw.2,
      fun hvw => hw.1 (hQtrans _ _ _ huv hvw)⟩
  · rintro hw ⟨u, v, w, huv, -, -, -, nuw, nwv, -⟩
    rcases hw u v w huv with h | h
    · exact nuw h
    · exact nwv h

/-- Theorem B again: `P = {1 ≺ 2}` on three items is not a weak order, so `L(P)` is not
gated in `S_3`. -/
theorem B_not_gated_via_nested : ¬ GatedIn (fun _ => True) (LinExt lockB) := by
  rw [gated_in_Sn_iff_weakOrder (by decide) (by decide)]
  intro h
  have := h 0 1 2 ⟨rfl, rfl⟩
  revert this
  decide

/-- **Corollary.** `T_layers` is gated in `L(P)`; the gate is the layer gate. -/
theorem layer_gated_in_LP {P : Fin n → Fin n → Prop} {ℓ : Fin n → ℕ} :
    GatedIn (LinExt P) (InTier ℓ) :=
  fun σ _ => ⟨gate ℓ σ, gate_inTier ℓ σ, (A_tier_gated ℓ σ).2.1⟩

/-- **Corollary.** `T_front ∩ L(P)` is gated in `L(P)`; the gate is the front gate. -/
theorem ff_gated_in_LP {P : Fin n → Fin n → Prop} {ℓ : Fin n → ℕ} (hℓ : LayerCompat P ℓ) :
    GatedIn (LinExt P) (fun p => LinExt P p ∧ InTier (frontKey ℓ) p) :=
  fun σ hσ => ⟨gate (frontKey ℓ) σ, (C_lock_preserving_retraction hℓ hσ).1,
    fun τ hτ => (A_tier_gated (frontKey ℓ) σ).2.1 τ hτ.2⟩

/-- Pareto instance: peel layers are gated in `L(P)`. -/
theorem pareto_layer_gated_in_LP {d : ℕ} {α : Type*} [LinearOrder α]
    (pts : Fin n → Fin d → α) : GatedIn (LinExt (domLock pts)) (InTier (peel pts)) :=
  layer_gated_in_LP

/-- Pareto instance: front-first rankings in `L(P)` are gated in `L(P)`. -/
theorem pareto_ff_gated_in_LP {d : ℕ} {α : Type*} [LinearOrder α]
    (pts : Fin n → Fin d → α) :
    GatedIn (LinExt (domLock pts))
      (fun p => LinExt (domLock pts) p ∧ InTier (frontKey (peel pts)) p) :=
  ff_gated_in_LP (peel_layerCompat pts)

/-! ### Theorem 3: projections commute on certified orders -/

/-- **Theorem 3.** Let `P` be a strict partial order, `ℓ` compatible layers, and `σ` with no
231 sandwich. Then the repair `τs` of `σ` is the unique nearest point of `L(P)`, it lies
between `σ` and the layer gate of `σ`, it has the same layer gate as `σ`, and its front gate
`g = gate_front(τs)` lies in `T_front ∩ L(P)`, is a gate of `T_front ∩ L(P)` both for `σ` and
for `τs` (so the unique nearest point there from `σ` and from `τs`), and `τs` lies between `σ`
and `g`. -/
theorem certified_projections {P : Fin n → Fin n → Prop} [DecidableRel P]
    (hirr : ∀ u, ¬ P u u) (htrans : ∀ u v w, P u v → P v w → P u w)
    {ℓ : Fin n → ℕ} (hℓ : LayerCompat P ℓ) {σ : Equiv.Perm (Fin n)}
    (hns : ¬ Sandwich231 P σ) :
    ∃ τs, LinExt P τs ∧ (∀ x y, τs.symm x < τs.symm y ↔ repairRel P σ x y) ∧
      kdist σ τs = (brokenLocks P σ).card ∧
      IsLeast {k | ∃ τ, LinExt P τ ∧ kdist σ τ = k} (kdist σ τs) ∧
      (∀ τ, LinExt P τ → kdist σ τ ≤ kdist σ τs → τ = τs) ∧
      kdist σ τs + kdist τs (gate ℓ σ) = kdist σ (gate ℓ σ) ∧
      gate ℓ τs = gate ℓ σ ∧
      (LinExt P (gate (frontKey ℓ) τs) ∧ InTier (frontKey ℓ) (gate (frontKey ℓ) τs)) ∧
      kdist σ τs + kdist τs (gate (frontKey ℓ) τs) = kdist σ (gate (frontKey ℓ) τs) ∧
      (∀ ρ, LinExt P ρ → InTier (frontKey ℓ) ρ →
        kdist σ ρ = kdist σ (gate (frontKey ℓ) τs) + kdist (gate (frontKey ℓ) τs) ρ) ∧
      (∀ ρ, LinExt P ρ → InTier (frontKey ℓ) ρ →
        kdist σ ρ ≤ kdist σ (gate (frontKey ℓ) τs) → ρ = gate (frontKey ℓ) τs) ∧
      (∀ ρ, LinExt P ρ → InTier (frontKey ℓ) ρ →
        kdist τs ρ = kdist τs (gate (frontKey ℓ) τs) + kdist (gate (frontKey ℓ) τs) ρ) ∧
      (∀ ρ, LinExt P ρ → InTier (frontKey ℓ) ρ →
        kdist τs ρ ≤ kdist τs (gate (frontKey ℓ) τs) → ρ = gate (frontKey ℓ) τs) := by
  obtain ⟨τs, hτs, hk⟩ := tax_zero_of_no_sandwich231 hirr htrans hns
  have hord := repair_order_of_kdist_eq_broken hτs hk
  -- `τs` keeps `σ`'s order on `x, y` unless `y ≺ x`.
  have hkeep : ∀ x y, σ.symm x < σ.symm y → ¬ P y x → τs.symm x < τs.symm y :=
    fun x y hs hyx => (hord x y).2 (Or.inl ⟨hs, hyx⟩)
  have hgC := (C_lock_preserving_retraction hℓ hτs).1
  have hgate : ∀ ρ, LinExt P ρ → InTier (frontKey ℓ) ρ →
      kdist σ ρ = kdist σ (gate (frontKey ℓ) τs) + kdist (gate (frontKey ℓ) τs) ρ := by
    intro ρ hρ hρF
    refine (kdist_add_of_between ?_).symm
    intro x y hs hρxy
    rw [gate_lt_iff]
    rcases lt_or_eq_of_le (hρF.le_of_lt hρxy) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hkeep x y hs fun hyx => lt_asymm hρxy (hρ y x hyx)⟩
  have hgateT : ∀ ρ, LinExt P ρ → InTier (frontKey ℓ) ρ →
      kdist τs ρ = kdist τs (gate (frontKey ℓ) τs) + kdist (gate (frontKey ℓ) τs) ρ :=
    fun ρ _ hρF => (A_tier_gated (frontKey ℓ) τs).2.1 ρ hρF
  refine ⟨τs, hτs, hord, hk, ⟨⟨τs, hτs, rfl⟩, ?_⟩, ?_, ?_, ?_, hgC, ?_, hgate, ?_, hgateT,
    ?_⟩
  · rintro k ⟨τ, hτ, rfl⟩
    rw [hk]
    exact brokenLocks_le_kdist σ hτ
  · intro τ hτ hle
    have hk' : kdist σ τ = (brokenLocks P σ).card := by
      have := brokenLocks_le_kdist σ hτ
      omega
    apply eq_of_symm_lt_iff
    intro x y
    rw [repair_order_of_kdist_eq_broken hτ hk', hord]
  · apply kdist_add_of_between
    intro x y hs hgxy
    exact hkeep x y hs fun hyx =>
      absurd ((gate_inTier ℓ σ).le_of_lt hgxy) (not_le.mpr (hℓ y x hyx))
  · apply eq_of_symm_lt_iff
    intro x y
    rw [gate_lt_iff, gate_lt_iff]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rcases (hord x y).1 h' with ⟨hs, -⟩ | ⟨-, hxy⟩
        · exact hs
        · exact absurd h (hℓ x y hxy).ne
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, hkeep x y h' fun hyx => (hℓ y x hyx).ne h.symm⟩
  · apply kdist_add_of_between
    intro x y hs hgxy
    rw [gate_lt_iff] at hgxy
    rcases hgxy with h | ⟨-, h⟩
    · exact hkeep x y hs fun hyx => absurd (frontKey_le_of_lock hℓ y x hyx) (not_le.mpr h)
    · exact h
  · intro ρ hρ hρF hle
    have h1 := hgate ρ hρ hρF
    have h0 : kdist (gate (frontKey ℓ) τs) ρ = 0 := by omega
    exact (kdist_eq_zero_iff.mp h0).symm
  · intro ρ hρ hρF hle
    have h1 := hgateT ρ hρ hρF
    have h0 : kdist (gate (frontKey ℓ) τs) ρ = 0 := by omega
    exact (kdist_eq_zero_iff.mp h0).symm

/-! ### The front projection is `gate_front(τs)`, not the raw front gate `gate_front(σ)`

`P` is the chain `0 ≺ 1 ≺ 2` with layers `1, 2, 3`, and `σ = 210` has no 231 sandwich. Its
repair is `τs = 012`, while the raw front gate `gate_front(σ) = 021` keeps `σ`'s order on the
non-front pair `{1, 2}`. So `τs` is not between `σ` and `gate_front(σ)` (`3 + 1 ≠ 2`), and
`021` is not a linear extension of `P`: reading `π_FF(σ)` as the raw front gate
`gate (frontKey ℓ) σ` is ruled out, while Theorem 3 holds with `gate (frontKey ℓ) τs`. -/

/-- `σ = 210`. -/
def σW : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

/-- `021`. -/
def gW : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

theorem thm3_front_witness :
    ¬ Sandwich231 (fun u v : Fin 3 => u < v) σW ∧
    LinExt (fun u v : Fin 3 => u < v) 1 ∧
    kdist σW 1 = (brokenLocks (fun u v : Fin 3 => u < v) σW).card ∧
    gate (frontKey (fun i : Fin 3 => i.val + 1)) σW = gW ∧
    kdist σW 1 + kdist 1 gW ≠ kdist σW gW ∧
    ¬ LinExt (fun u v : Fin 3 => u < v) gW := by
  refine ⟨by unfold Sandwich231; decide, by decide, by decide, ?_, by decide, by decide⟩
  apply eq_of_symm_lt_iff
  intro x y
  rw [gate_lt_iff]
  revert x y
  decide

end SwapDistance
