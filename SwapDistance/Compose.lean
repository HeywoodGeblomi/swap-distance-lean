/-
Composition. For a front-first ranking the inversion set splits into
`V_front`, the front-front pairs, and the block-block pairs. The block-block
count is the Kendall distance of the induced block ranking, so Theorem A on
that block gives the extra `K*`. The minimum adjacent-swap distance from `rs`
into the combined target is `|V_front| + K*`.
-/

module

public import SwapDistance.KStar
public import SwapDistance.Tier
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace SwapDistance

variable {n : ℕ} {α : Type*} [LinearOrder α]

def blockSet (ℓ : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 1 < ℓ i

def occSet (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun t => p t ∈ blockSet ℓ

lemma occSet_card (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    (occSet ℓ p).card = (blockSet ℓ).card := by
  have hmap : occSet ℓ p = (blockSet ℓ).map p.symm.toEmbedding := by
    ext t
    simp only [occSet, blockSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.toEmbedding, RelEmbedding.coe_toEmbedding, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      refine ⟨p t, ?_, by simp⟩
      simpa [blockSet, occSet] using h
    · rintro ⟨i, hi, ht⟩
      have hpt : p t = i := by
        have : p (p.symm i) = i := by simp
        simpa [ht] using this
      simpa [occSet, hpt] using hi
  rw [hmap, Finset.card_map]

def blockIso (ℓ : Fin n → ℕ) : Fin (blockSet ℓ).card ≃o blockSet ℓ :=
  (blockSet ℓ).orderIsoOfFin rfl

def occIso (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    Fin (blockSet ℓ).card ≃o occSet ℓ p :=
  (occSet ℓ p).orderIsoOfFin (occSet_card ℓ p)

def blockAttr (ℓ : Fin n → ℕ) (a : Fin n → α) : Fin (blockSet ℓ).card → α :=
  fun t => a (blockIso ℓ t)

def blockList (ℓ : Fin n → ℕ) : List (Fin n) :=
  (blockSet ℓ).sort (· ≤ ·)

def occList (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : List (Fin n) :=
  (occSet ℓ p).sort (· ≤ ·)

lemma blockList_length (ℓ : Fin n → ℕ) : (blockList ℓ).length = (blockSet ℓ).card := by
  rw [blockList]
  exact Finset.length_sort (· ≤ ·)

lemma occList_length (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    (occList ℓ p).length = (blockSet ℓ).card := by
  rw [occList, Finset.length_sort, occSet_card]

lemma mem_blockList {ℓ : Fin n → ℕ} {i : Fin n} : i ∈ blockList ℓ ↔ i ∈ blockSet ℓ := by
  simp [blockList, Finset.mem_sort]

lemma mem_occList {ℓ : Fin n → ℕ} {p : Equiv.Perm (Fin n)} {t : Fin n} :
    t ∈ occList ℓ p ↔ t ∈ occSet ℓ p := by
  simp [occList, Finset.mem_sort]

lemma blockList_nodup (ℓ : Fin n → ℕ) : (blockList ℓ).Nodup := by
  rw [blockList]
  exact Finset.sort_nodup (blockSet ℓ) (· ≤ ·)

lemma occList_nodup (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : (occList ℓ p).Nodup := by
  rw [occList]
  exact Finset.sort_nodup (occSet ℓ p) (· ≤ ·)

lemma coe_blockIso (ℓ : Fin n → ℕ) (s : Fin (blockSet ℓ).card) :
    (blockIso ℓ s : Fin n) =
      (blockList ℓ)[s.val]'(by rw [blockList_length]; exact s.isLt) := by
  simp [blockIso, blockList, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]

lemma coe_occIso (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (t : Fin (blockSet ℓ).card) :
    (occIso ℓ p t : Fin n) =
      (occList ℓ p)[t.val]'(by rw [occList_length]; exact t.isLt) := by
  simp [occIso, occList, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]

lemma occItem_mem_block (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (t : Fin (blockSet ℓ).card) :
    p (occIso ℓ p t) ∈ blockSet ℓ := by
  have hpos := (occIso ℓ p t).property
  simpa only [occSet, Finset.mem_filter, Finset.mem_univ, true_and] using hpos

/-- The ranking of the non-front block: `rs` order of block items against appearance order. -/
def induced (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (blockSet ℓ).card) where
  toFun t :=
    Fin.cast (blockList_length ℓ)
      ⟨(blockList ℓ).idxOf (p ((occList ℓ p).get (Fin.cast (occList_length ℓ p).symm t))), by
        rw [List.idxOf_lt_length_iff, mem_blockList]
        have hpos :
            (occList ℓ p).get (Fin.cast (occList_length ℓ p).symm t) ∈ occSet ℓ p := by
          rw [← mem_occList]
          exact List.get_mem _ _
        simpa [occSet] using hpos⟩
  invFun s :=
    Fin.cast (occList_length ℓ p)
      ⟨(occList ℓ p).idxOf (p.symm ((blockList ℓ).get (Fin.cast (blockList_length ℓ).symm s))), by
        rw [List.idxOf_lt_length_iff, mem_occList]
        simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Equiv.apply_symm_apply, ← mem_blockList]
        exact List.get_mem _ _⟩
  left_inv t := by
    apply Fin.ext
    dsimp
    rw [List.getElem_idxOf]
    rw [Equiv.symm_apply_apply]
    rw [List.Nodup.idxOf_getElem (occList_nodup ℓ p)]
  right_inv s := by
    apply Fin.ext
    dsimp
    rw [List.getElem_idxOf]
    rw [Equiv.apply_symm_apply]
    rw [List.Nodup.idxOf_getElem (blockList_nodup ℓ)]

lemma induced_apply (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (t : Fin (blockSet ℓ).card) :
    induced ℓ p t =
      (blockIso ℓ).symm ⟨p (occIso ℓ p t), occItem_mem_block ℓ p t⟩ := by
  apply Fin.ext
  simp only [induced, Fin.val_cast, blockIso, Finset.orderIsoOfFin_symm_apply, coe_occIso]
  rfl

lemma blockPos_mem_occ (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (s : Fin (blockSet ℓ).card) :
    p.symm (blockIso ℓ s) ∈ occSet ℓ p := by
  simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.apply_symm_apply]
  exact (blockIso ℓ s).property

lemma induced_symm_apply (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (s : Fin (blockSet ℓ).card) :
    (induced ℓ p).symm s =
      (occIso ℓ p).symm ⟨p.symm (blockIso ℓ s), blockPos_mem_occ ℓ p s⟩ := by
  apply (induced ℓ p).injective
  rw [Equiv.apply_symm_apply, induced_apply]
  have hsub :
      (⟨p (occIso ℓ p ((occIso ℓ p).symm ⟨p.symm (blockIso ℓ s), blockPos_mem_occ ℓ p s⟩)),
        occItem_mem_block ℓ p _⟩ : blockSet ℓ) =
      blockIso ℓ s := by
    apply Subtype.ext
    simp only [Subtype.coe_mk]
    rw [OrderIso.apply_symm_apply]
    exact Equiv.apply_symm_apply p _
  rw [hsub]
  exact ((blockIso ℓ).symm_apply_apply s).symm

lemma blockIso_coe_lt_iff (ℓ : Fin n → ℕ) (s1 s2 : Fin (blockSet ℓ).card) :
    (blockIso ℓ s1 : Fin n) < (blockIso ℓ s2 : Fin n) ↔ s1 < s2 := by
  rw [Subtype.coe_lt_coe]
  exact (blockIso ℓ).lt_iff_lt

lemma induced_symm_lt_iff (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (s1 s2 : Fin (blockSet ℓ).card) :
    (induced ℓ p).symm s1 < (induced ℓ p).symm s2 ↔
      p.symm (blockIso ℓ s1) < p.symm (blockIso ℓ s2) := by
  rw [induced_symm_apply, induced_symm_apply, (occIso ℓ p).symm.lt_iff_lt, Subtype.mk_lt_mk]

def blockInversions (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (invSet p).filter fun q => q.1 ∈ blockSet ℓ ∧ q.2 ∈ blockSet ℓ

lemma mem_blockInversions {ℓ : Fin n → ℕ} {p : Equiv.Perm (Fin n)} {i j : Fin n} :
    (i, j) ∈ blockInversions ℓ p ↔
      i < j ∧ p.symm j < p.symm i ∧ i ∈ blockSet ℓ ∧ j ∈ blockSet ℓ := by
  simp only [blockInversions, mem_invSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hij, hpos⟩, hi, hj⟩
    exact ⟨hij, hpos, hi, hj⟩
  · rintro ⟨hij, hpos, hi, hj⟩
    exact ⟨⟨hij, hpos⟩, hi, hj⟩

def frontInversions (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (invSet p).filter fun q => q.1 ∉ blockSet ℓ ∧ q.2 ∉ blockSet ℓ

theorem frontFirst_cross_eq (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p) :
    (invSet p).filter (fun q => q.1 ∈ blockSet ℓ ∧ q.2 ∉ blockSet ℓ) = VFront ℓ := by
  apply Finset.ext
  rintro ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_invSet, VFront, blockSet]
  constructor
  · rintro ⟨⟨hij, _⟩, hi, hj⟩
    have hj1 : ℓ j = 1 := by
      have hle := hℓ j
      omega
    exact ⟨hij, hi, hj1⟩
  · rintro ⟨hij, hi, hj⟩
    refine ⟨⟨hij, ?_⟩, hi, by simp [hj]⟩
    by_contra hnot
    have hle : p.symm i ≤ p.symm j := le_of_not_gt hnot
    have hmono : frontKey ℓ i ≤ frontKey ℓ j := by
      simpa [Function.comp] using hp hle
    simp [frontKey, hi, hj] at hmono

def blockInvEquiv (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    {q // q ∈ invSet (induced ℓ p)} ≃ {q // q ∈ blockInversions ℓ p} where
  toFun q :=
    ⟨((blockIso ℓ q.1.1 : Fin n), (blockIso ℓ q.1.2 : Fin n)), by
      obtain ⟨hs, hpos⟩ := mem_invSet.mp q.2
      rw [mem_blockInversions]
      exact ⟨(blockIso_coe_lt_iff ℓ _ _).2 hs, (induced_symm_lt_iff ℓ p _ _).1 hpos,
        (blockIso ℓ q.1.1).property, (blockIso ℓ q.1.2).property⟩⟩
  invFun b :=
    ⟨((blockIso ℓ).symm ⟨b.1.1, (mem_blockInversions.mp b.2).2.2.1⟩,
      (blockIso ℓ).symm ⟨b.1.2, (mem_blockInversions.mp b.2).2.2.2⟩), by
      obtain ⟨hij, hpos, hi, hj⟩ := mem_blockInversions.mp b.2
      rw [mem_invSet]
      refine ⟨?_, ?_⟩
      · rw [(blockIso ℓ).symm.lt_iff_lt, Subtype.mk_lt_mk]
        exact hij
      · rw [induced_symm_lt_iff]
        have h1 := congrArg Subtype.val ((blockIso ℓ).apply_symm_apply ⟨b.1.1, hi⟩)
        have h2 := congrArg Subtype.val ((blockIso ℓ).apply_symm_apply ⟨b.1.2, hj⟩)
        rw [h2, h1]
        exact hpos⟩
  left_inv q := by
    apply Subtype.ext
    dsimp
    apply Prod.ext
    · exact (blockIso ℓ).symm_apply_apply q.1.1
    · exact (blockIso ℓ).symm_apply_apply q.1.2
  right_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((blockIso ℓ).apply_symm_apply ⟨b.1.1, (mem_blockInversions.mp b.2).2.2.1⟩)
    · exact congrArg Subtype.val
        ((blockIso ℓ).apply_symm_apply ⟨b.1.2, (mem_blockInversions.mp b.2).2.2.2⟩)

theorem kendall_induced (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    kendall (induced ℓ p) = (blockInversions ℓ p).card := by
  rw [kendall]
  exact Finset.card_eq_of_equiv (blockInvEquiv ℓ p)

lemma blockCard_le (ℓ : Fin n → ℕ) : (blockSet ℓ).card ≤ n := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (blockSet ℓ))

lemma front_card (ℓ : Fin n → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (Finset.univ.filter fun i => ℓ i = 1).card = n - (blockSet ℓ).card := by
  have hdisj : Disjoint (blockSet ℓ) (Finset.univ.filter fun i => ℓ i = 1) := by
    rw [Finset.disjoint_left]
    intro i hi hfront
    simp [blockSet] at hi
    simp at hfront
    omega
  have hunion : blockSet ℓ ∪ Finset.univ.filter (fun i => ℓ i = 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, blockSet]
    constructor
    · intro _; trivial
    · intro _
      have hle := hℓ i
      by_cases h : 1 < ℓ i
      · exact Or.inl h
      · exact Or.inr (by omega)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  simp [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- In a front-first ranking the block occupies the final `(blockSet).card` positions. -/
lemma frontFirst_block_position (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p) {t : Fin n}
    (ht : t.val < n - (blockSet ℓ).card) : ℓ (p t) = 1 := by
  by_contra hne
  have hblock : 1 < ℓ (p t) := by
    have hle := hℓ (p t)
    omega
  have hlater : ∀ s : Fin n, t.val ≤ s.val → ℓ (p s) ≠ 1 := by
    intro s hs h1
    have hts : t ≤ s := Fin.le_iff_val_le_val.mpr hs
    have hmono : frontKey ℓ (p t) ≤ frontKey ℓ (p s) := by
      simpa [Function.comp] using hp hts
    simp [frontKey, hblock, h1] at hmono
  let zeros : Finset (Fin n) := Finset.univ.filter fun s => ℓ (p s) = 1
  have hsub : zeros ⊆ Finset.univ.filter fun s => s.val < t.val := by
    intro s hs
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    exact hlater s (by omega) hs
  have hcard_le : zeros.card ≤ t.val := by
    have hle := Finset.card_le_card hsub
    have hfilter : (Finset.univ.filter fun s : Fin n => s.val < t.val).card = min n t.val := by
      simpa using (Fin.card_filter_val_lt (n := n) (m := t.val))
    have hmin : min n t.val = t.val := by
      have ht_lt : t.val < n := t.isLt
      omega
    rw [hfilter, hmin] at hle
    exact hle
  have hmap : zeros = (Finset.univ.filter fun i => ℓ i = 1).map p.symm.toEmbedding := by
    ext s
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding, Function.Embedding.coeFn_mk]
    constructor
    · intro hs
      exact ⟨p s, by simpa using hs, by simp⟩
    · rintro ⟨i, hi, hs⟩
      have hps : p s = i := by
        have : p (p.symm i) = i := by simp
        simpa [hs] using this
      simpa [hps] using hi
  have hzeros : zeros.card = n - (blockSet ℓ).card := by
    rw [hmap, Finset.card_map, front_card ℓ hℓ]
  omega

lemma frontFirst_suffix_block (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p) {t : Fin n}
    (ht : n - (blockSet ℓ).card ≤ t.val) : 1 < ℓ (p t) := by
  by_contra hnot
  have h1 : ℓ (p t) = 1 := by
    have hle := hℓ (p t)
    omega
  let zeros : Finset (Fin n) := Finset.univ.filter fun s => ℓ (p s) = 1
  have hprefix : Finset.univ.filter (fun s : Fin n => s.val < n - (blockSet ℓ).card) ⊆ zeros := by
    intro s hs
    have hs' : s.val < n - (blockSet ℓ).card := by simpa using hs
    have hfront := frontFirst_block_position ℓ p hℓ hp hs'
    simpa [zeros, hfront]
  have hnotprefix : t ∉ Finset.univ.filter fun s : Fin n => s.val < n - (blockSet ℓ).card := by
    simp
    omega
  have hdisj :
      Disjoint (Finset.univ.filter fun s : Fin n => s.val < n - (blockSet ℓ).card)
        ({t} : Finset (Fin n)) := by
    rw [Finset.disjoint_left]
    intro s hs ht'
    simp at ht'
    rw [ht'] at hs
    exact hnotprefix hs
  have hsub :
      (Finset.univ.filter fun s : Fin n => s.val < n - (blockSet ℓ).card) ∪ {t} ⊆ zeros := by
    intro s hs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hs
    rcases hs with hs | hs
    · exact hprefix (by simpa using hs)
    · simpa [zeros, hs, h1]
  have hfilter :
      (Finset.univ.filter fun s : Fin n => s.val < n - (blockSet ℓ).card).card =
        n - (blockSet ℓ).card := by
    have hraw : (Finset.univ.filter fun s : Fin n => s.val < n - (blockSet ℓ).card).card =
        min n (n - (blockSet ℓ).card) := by
      simpa using (Fin.card_filter_val_lt (n := n) (m := n - (blockSet ℓ).card))
    have hm : (blockSet ℓ).card ≤ n := blockCard_le ℓ
    omega
  have hcard : (n - (blockSet ℓ).card) + 1 ≤ zeros.card := by
    have hunion := Finset.card_union_of_disjoint hdisj
    rw [hfilter, Finset.card_singleton] at hunion
    exact le_trans (le_of_eq hunion.symm) (Finset.card_le_card hsub)
  have hmap : zeros = (Finset.univ.filter fun i => ℓ i = 1).map p.symm.toEmbedding := by
    ext s
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding, Function.Embedding.coeFn_mk]
    constructor
    · intro hs
      exact ⟨p s, by simpa using hs, by simp⟩
    · rintro ⟨i, hi, hs⟩
      have hps : p s = i := by
        have : p (p.symm i) = i := by simp
        simpa [hs] using this
      simpa [hps] using hi
  have hzeros : zeros.card = n - (blockSet ℓ).card := by
    rw [hmap, Finset.card_map, front_card ℓ hℓ]
  omega

/-- The `t`-th position of the non-front block, once the front occupies a prefix. -/
def blockPos (ℓ : Fin n → ℕ) (t : Fin (blockSet ℓ).card) : Fin n :=
  ⟨n - (blockSet ℓ).card + t.val, by
    have hm : (blockSet ℓ).card ≤ n := blockCard_le ℓ
    have ht : t.val < (blockSet ℓ).card := t.isLt
    omega⟩

lemma blockPos_strictMono (ℓ : Fin n → ℕ) : StrictMono (blockPos ℓ) := by
  intro t1 t2 h
  rw [Fin.lt_def]
  simp only [blockPos]
  exact Nat.add_lt_add_left (Fin.lt_def.mp h) _

lemma strictMono_surj {s : Finset (Fin n)} (φ : Fin s.card → Fin n)
    (hφ : StrictMono φ) (hφs : ∀ t, φ t ∈ s) {i : Fin n} (hi : i ∈ s) : ∃ t, φ t = i := by
  have himg : Finset.univ.image φ = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hx
      rw [← ht]
      exact hφs t
    · rw [Finset.card_image_of_injective _ hφ.injective, Finset.card_univ, Fintype.card_fin]
  have : i ∈ Finset.univ.image φ := by rwa [himg]
  simpa using this

lemma enum_unique {s : Finset (Fin n)} (φ ψ : Fin s.card → Fin n)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hφs : ∀ t, φ t ∈ s) (hψs : ∀ t, ψ t ∈ s) (t : Fin s.card) : φ t = ψ t := by
  have hpredφ : (s.filter fun i => i < φ t).card = t.val := by
    classical
    let below : Finset (Fin s.card) := Finset.univ.filter fun u => u < t
    have hbij : (s.filter fun i => i < φ t) = below.image φ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, below]
      constructor
      · intro ⟨hi, hlt⟩
        obtain ⟨u, hu⟩ := strictMono_surj φ hφ hφs hi
        refine ⟨u, ?_, hu⟩
        rw [← hu] at hlt
        exact hφ.lt_iff_lt.mp hlt
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hφs u, hφ hu⟩
    have hcardb : below.card = t.val := by
      have hraw : (Finset.univ.filter fun u : Fin s.card => u.val < t.val).card = min s.card t.val := by
        simpa using (Fin.card_filter_val_lt (n := s.card) (m := t.val))
      have hlt : t.val < s.card := t.isLt
      have heq : below = Finset.univ.filter fun u : Fin s.card => u.val < t.val := by
        ext u
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      rw [heq, hraw]
      omega
    rw [hbij, Finset.card_image_of_injective _ hφ.injective, hcardb]
  have hpredψ : (s.filter fun i => i < ψ t).card = t.val := by
    classical
    let below : Finset (Fin s.card) := Finset.univ.filter fun u => u < t
    have hbij : (s.filter fun i => i < ψ t) = below.image ψ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, below]
      constructor
      · intro ⟨hi, hlt⟩
        obtain ⟨u, hu⟩ := strictMono_surj ψ hψ hψs hi
        refine ⟨u, ?_, hu⟩
        rw [← hu] at hlt
        exact hψ.lt_iff_lt.mp hlt
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hψs u, hψ hu⟩
    have hcardb : below.card = t.val := by
      have hraw : (Finset.univ.filter fun u : Fin s.card => u.val < t.val).card = min s.card t.val := by
        simpa using (Fin.card_filter_val_lt (n := s.card) (m := t.val))
      have hlt : t.val < s.card := t.isLt
      have heq : below = Finset.univ.filter fun u : Fin s.card => u.val < t.val := by
        ext u
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      rw [heq, hraw]
      omega
    rw [hbij, Finset.card_image_of_injective _ hψ.injective, hcardb]
  have hmemφ : φ t ∈ s.filter fun i => i < φ t ∨ i = φ t := by
    simp [hφs t]
  -- the unique element whose predecessor count is `t.val` is the least element of the complement
  have : φ t = ψ t := by
    by_contra hne
    have hlt : φ t < ψ t ∨ ψ t < φ t := lt_or_gt_of_ne hne
    rcases hlt with hlt | hlt
    · have : φ t ∈ s.filter fun i => i < ψ t := by simp [hφs t, hlt]
      have hcard := Finset.card_le_card (Finset.subset_insert (ψ t) (s.filter fun i => i < ψ t))
      -- too indirect; compare membership directly
      have hltcard : (s.filter fun i => i < φ t).card < (s.filter fun i => i < ψ t).card := by
        have hss : s.filter (fun i => i < φ t) ⊂ s.filter fun i => i < ψ t := by
          refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
          · intro i hi
            have ⟨hiS, hiL⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hiS, lt_trans hiL hlt⟩
          · refine fun hsub => ?_
            have hmem := hsub (Finset.mem_filter.mpr ⟨hφs t, hlt⟩)
            simp at hmem
        exact Finset.card_lt_card hss
      omega
    · have hltcard : (s.filter fun i => i < ψ t).card < (s.filter fun i => i < φ t).card := by
        have hss : s.filter (fun i => i < ψ t) ⊂ s.filter fun i => i < φ t := by
          refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
          · intro i hi
            have ⟨hiS, hiL⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hiS, lt_trans hiL hlt⟩
          · refine fun hsub => ?_
            have hmem := hsub (Finset.mem_filter.mpr ⟨hψs t, hlt⟩)
            simp at hmem
        exact Finset.card_lt_card hss
      omega
  exact this

lemma coe_occIso_strictMono (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    StrictMono (fun t => (occIso ℓ p t : Fin n)) := by
  intro t1 t2 h
  have hsub : occIso ℓ p t1 < occIso ℓ p t2 := (occIso ℓ p).lt_iff_lt.mpr h
  exact Subtype.coe_lt_coe.mpr hsub

lemma coe_blockIso_strictMono (ℓ : Fin n → ℕ) :
    StrictMono (fun t => (blockIso ℓ t : Fin n)) := by
  intro t1 t2 h
  exact (blockIso_coe_lt_iff ℓ t1 t2).mpr h

lemma frontFirst_occIso (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p) (t : Fin (blockSet ℓ).card) :
    (occIso ℓ p t : Fin n) = blockPos ℓ t := by
  let e : Fin (occSet ℓ p).card ≃o Fin (blockSet ℓ).card := Fin.castOrderIso (occSet_card ℓ p)
  have hφ : StrictMono (fun u => (occIso ℓ p (e u) : Fin n)) := by
    intro u1 u2 hu
    exact coe_occIso_strictMono ℓ p ((e.lt_iff_lt).mpr hu)
  have hψ : StrictMono (fun u => blockPos ℓ (e u)) := by
    intro u1 u2 hu
    exact blockPos_strictMono ℓ ((e.lt_iff_lt).mpr hu)
  have hφs : ∀ u, (occIso ℓ p (e u) : Fin n) ∈ occSet ℓ p := fun u => (occIso ℓ p (e u)).property
  have hψs : ∀ u, blockPos ℓ (e u) ∈ occSet ℓ p := by
    intro u
    have hlt : 1 < ℓ (p (blockPos ℓ (e u))) :=
      frontFirst_suffix_block ℓ p hℓ hp (by
        show n - (blockSet ℓ).card ≤ (blockPos ℓ (e u)).val
        simp only [blockPos]
        omega)
    simpa [occSet, blockSet] using hlt
  have h := enum_unique (s := occSet ℓ p) (fun u => (occIso ℓ p (e u) : Fin n))
    (fun u => blockPos ℓ (e u)) hφ hψ hφs hψs (e.symm t)
  simpa [e] using h

lemma induced_sort (ℓ : Fin n → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    induced ℓ (Tuple.sort (frontKey ℓ)) = 1 := by
  apply Equiv.ext
  intro t
  have hp : InTier (frontKey ℓ) (Tuple.sort (frontKey ℓ)) := L5_inTier_sort _
  rw [induced_apply, Equiv.Perm.one_apply]
  have hocc := frontFirst_occIso ℓ (Tuple.sort (frontKey ℓ)) hℓ hp t
  have hitem :
      Tuple.sort (frontKey ℓ) (blockPos ℓ t) = (blockIso ℓ t : Fin n) := by
    have hψs : ∀ u, Tuple.sort (frontKey ℓ) (blockPos ℓ u) ∈ blockSet ℓ := by
      intro u
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact frontFirst_suffix_block ℓ (Tuple.sort (frontKey ℓ)) hℓ hp (by
        simp only [blockPos]
        have hm : (blockSet ℓ).card ≤ n := blockCard_le ℓ
        omega)
    have hψ : StrictMono (fun u => Tuple.sort (frontKey ℓ) (blockPos ℓ u)) := by
      intro u1 u2 hu
      have hpos : blockPos ℓ u1 < blockPos ℓ u2 := blockPos_strictMono ℓ hu
      have hlt1 : 1 < ℓ (Tuple.sort (frontKey ℓ) (blockPos ℓ u1)) := by
        simpa [blockSet] using hψs u1
      have hlt2 : 1 < ℓ (Tuple.sort (frontKey ℓ) (blockPos ℓ u2)) := by
        simpa [blockSet] using hψs u2
      have hkey1 : frontKey ℓ (Tuple.sort (frontKey ℓ) (blockPos ℓ u1)) = 1 := by
        simp [frontKey, hlt1]
      have hkey2 : frontKey ℓ (Tuple.sort (frontKey ℓ) (blockPos ℓ u2)) = 1 := by
        simp [frontKey, hlt2]
      exact sort_stable (frontKey ℓ) _ _ hpos (by rw [hkey1, hkey2])
    exact enum_unique (s := blockSet ℓ) (fun u => Tuple.sort (frontKey ℓ) (blockPos ℓ u))
      (fun u => (blockIso ℓ u : Fin n)) hψ (coe_blockIso_strictMono ℓ) hψs
      (fun u => (blockIso ℓ u).property) t
  have hval : Tuple.sort (frontKey ℓ) (occIso ℓ (Tuple.sort (frontKey ℓ)) t) =
      (blockIso ℓ t : Fin n) := by
    rw [hocc]
    exact hitem
  have hsub :
      (⟨Tuple.sort (frontKey ℓ) (occIso ℓ (Tuple.sort (frontKey ℓ)) t),
        occItem_mem_block ℓ _ t⟩ : blockSet ℓ) =
      blockIso ℓ t := Subtype.ext hval
  rw [hsub]
  exact (blockIso ℓ).symm_apply_apply t

def blockShift (ℓ : Fin n → ℕ) (k : Fin ((blockSet ℓ).card - 1)) : Fin (n - 1) :=
  ⟨n - (blockSet ℓ).card + k.val, by
    have hk := k.isLt
    have hm : (blockSet ℓ).card ≤ n := blockCard_le ℓ
    omega⟩

lemma lo_blockShift (ℓ : Fin n → ℕ) (k : Fin ((blockSet ℓ).card - 1)) :
    lo (blockShift ℓ k) = blockPos ℓ ⟨k.val, by have hk := k.isLt; omega⟩ := by
  apply Fin.ext
  simp [blockShift, blockPos, lo_val]

lemma hi_blockShift (ℓ : Fin n → ℕ) (k : Fin ((blockSet ℓ).card - 1)) :
    hi (blockShift ℓ k) = blockPos ℓ ⟨k.val + 1, by have hk := k.isLt; omega⟩ := by
  apply Fin.ext
  simp only [blockShift, blockPos, hi_val]
  omega

lemma blockPos_adjSwap (ℓ : Fin n → ℕ) (k : Fin ((blockSet ℓ).card - 1))
    (t : Fin (blockSet ℓ).card) :
    adjSwap (blockShift ℓ k) (blockPos ℓ t) =
      blockPos ℓ (adjSwap (n := (blockSet ℓ).card) k t) := by
  have hlo : blockPos ℓ (lo (n := (blockSet ℓ).card) k) = lo (blockShift ℓ k) := by
    rw [lo_blockShift]
    congr 1
  have hhi : blockPos ℓ (hi (n := (blockSet ℓ).card) k) = hi (blockShift ℓ k) := by
    rw [hi_blockShift]
    congr 1
  by_cases h1 : t = lo (n := (blockSet ℓ).card) k
  · rw [h1, hlo, adjSwap_lo, adjSwap_lo, ← hhi]
  · by_cases h2 : t = hi (n := (blockSet ℓ).card) k
    · rw [h2, hhi, adjSwap_hi, adjSwap_hi, ← hlo]
    · have hne1 : blockPos ℓ t ≠ lo (blockShift ℓ k) := by
        intro h
        apply h1
        apply Fin.ext
        exact Nat.add_left_cancel
          (by simpa only [blockPos, blockShift, lo_val] using congrArg Fin.val h)
      have hne2 : blockPos ℓ t ≠ hi (blockShift ℓ k) := by
        intro h
        apply h2
        apply Fin.ext
        have hval : n - (blockSet ℓ).card + t.val =
            n - (blockSet ℓ).card + (k.val + 1) := by
          have hraw : n - (blockSet ℓ).card + t.val =
              n - (blockSet ℓ).card + k.val + 1 := by
            simpa only [blockPos, blockShift, hi_val] using congrArg Fin.val h
          simpa [Nat.add_assoc] using hraw
        have htv : t.val = k.val + 1 := Nat.add_left_cancel hval
        simp [hi_val, htv]
      rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2, adjSwap,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma frontFirst_blockShift (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p) (k : Fin ((blockSet ℓ).card - 1)) :
    InTier (frontKey ℓ) (p * adjSwap (blockShift ℓ k)) := by
  have hfun : frontKey ℓ ∘ (p * adjSwap (blockShift ℓ k)) = frontKey ℓ ∘ p := by
    funext t
    simp only [Function.comp, Equiv.Perm.mul_apply]
    by_cases h1 : t = lo (blockShift ℓ k)
    · rw [h1, adjSwap_lo]
      have hlo : 1 < ℓ (p (lo (blockShift ℓ k))) :=
        frontFirst_suffix_block ℓ p hℓ hp (by simp [lo_val, blockShift])
      have hhi : 1 < ℓ (p (hi (blockShift ℓ k))) :=
        frontFirst_suffix_block ℓ p hℓ hp (by
          have hm := blockCard_le ℓ
          simp [hi_val, blockShift]
          omega)
      simp [frontKey, hlo, hhi]
    · by_cases h2 : t = hi (blockShift ℓ k)
      · rw [h2, adjSwap_hi]
        have hlo : 1 < ℓ (p (lo (blockShift ℓ k))) :=
          frontFirst_suffix_block ℓ p hℓ hp (by simp [lo_val, blockShift])
        have hhi : 1 < ℓ (p (hi (blockShift ℓ k))) :=
          frontFirst_suffix_block ℓ p hℓ hp (by
            have hm := blockCard_le ℓ
            simp [hi_val, blockShift]
            omega)
        simp [frontKey, hlo, hhi]
      · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]
  show Monotone (frontKey ℓ ∘ (p * adjSwap (blockShift ℓ k)))
  rw [hfun]
  exact hp

lemma induced_blockShift (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p) (k : Fin ((blockSet ℓ).card - 1)) :
    induced ℓ (p * adjSwap (blockShift ℓ k)) =
      induced ℓ p * adjSwap (n := (blockSet ℓ).card) k := by
  apply Equiv.ext
  intro t
  have hfront' := frontFirst_blockShift ℓ p hℓ hp k
  simp only [Equiv.Perm.mul_apply, induced_apply]
  apply congrArg (blockIso ℓ).symm
  apply Subtype.ext
  simp only [frontFirst_occIso ℓ (p * adjSwap (blockShift ℓ k)) hℓ hfront' t,
    frontFirst_occIso ℓ p hℓ hp (adjSwap k t), blockPos_adjSwap]

lemma applyFrom_blockShift (ℓ : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (hℓ : ∀ i, 1 ≤ ℓ i) (hp : InTier (frontKey ℓ) p)
    (L : List (Fin ((blockSet ℓ).card - 1))) :
    InTier (frontKey ℓ) (applyFrom p (L.map (blockShift ℓ))) ∧
      induced ℓ (applyFrom p (L.map (blockShift ℓ))) =
        applyFrom (induced ℓ p) L := by
  induction L generalizing p with
  | nil =>
    exact ⟨hp, by simp⟩
  | cons k L ih =>
    have hfront := frontFirst_blockShift ℓ p hℓ hp k
    have hind := induced_blockShift ℓ p hℓ hp k
    have ih' := ih (p * adjSwap (blockShift ℓ k)) hfront
    simp only [List.map_cons, applyFrom_cons] at ih' ⊢
    refine ⟨ih'.1, ?_⟩
    rw [ih'.2, hind]

/-- Combined target: front-first, and the non-front block meets `Δ ≤ Δ*`. -/
def InMachine (ℓ : Fin n → ℕ) (a : Fin n → α) (Δstar : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  InTier (frontKey ℓ) p ∧
    delta (blockAttr ℓ a) (induced ℓ p) ≤ Δstar

/-- The minimum adjacent-swap distance from `rs` into the combined target is `|V_front| + K*`. -/
theorem composition (ℓ : Fin n → ℕ) (a : Fin n → α) (Δstar : ℕ)
    (hℓ : ∀ i, 1 ≤ ℓ i)
    (hfeas : feasible Δstar (S (blockAttr ℓ a) 1)) :
    (∀ p, InMachine ℓ a Δstar p →
      (VFront ℓ).card + Kstar (delta (blockAttr ℓ a) 1) Δstar ≤ kendall p) ∧
    (∃ L : List (Fin (n - 1)),
      L.length = (VFront ℓ).card + Kstar (delta (blockAttr ℓ a) 1) Δstar ∧
      InMachine ℓ a Δstar (applySwaps L)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have hcross := frontFirst_cross_eq ℓ p hℓ hp.1
    have hVsub : VFront ℓ ⊆ invSet p := by
      intro q hq
      have hq' : q ∈ (invSet p).filter (fun r => r.1 ∈ blockSet ℓ ∧ r.2 ∉ blockSet ℓ) := by
        rwa [hcross]
      exact (Finset.mem_filter.mp hq').1
    have hBsub : blockInversions ℓ p ⊆ invSet p := Finset.filter_subset _ _
    have hdisj : Disjoint (VFront ℓ) (blockInversions ℓ p) := by
      rw [Finset.disjoint_left]
      intro q hqV hqB
      rcases q with ⟨i, j⟩
      have htrip : i < j ∧ 1 < ℓ i ∧ ℓ j = 1 := by
        simpa [VFront] using hqV
      have hqV' : ℓ j = 1 := htrip.2.2
      have hj : j ∈ blockSet ℓ := (mem_blockInversions.mp hqB).2.2.2
      simp [blockSet] at hj
      omega
    have hsplit : (VFront ℓ).card + (blockInversions ℓ p).card ≤ kendall p := by
      rw [kendall, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hVsub hBsub)
    have hK : Kstar (delta (blockAttr ℓ a) 1) Δstar ≤ kendall (induced ℓ p) :=
      (theoremA (blockAttr ℓ a) Δstar hfeas).1 (induced ℓ p) hp.2
    rw [kendall_induced] at hK
    omega
  · rcases L6_T_front ℓ with ⟨-, hIn, -, -, ⟨Lf, hLen, hApply⟩, -⟩
    have hLen' : Lf.length = (VFront ℓ).card := by
      rw [hLen, V_frontKey_eq_VFront ℓ hℓ]
    obtain ⟨q, hq, Lb, hLb, hLbLen⟩ :=
      exists_fair_path (blockAttr ℓ a) Δstar (1 : Equiv.Perm (Fin (blockSet ℓ).card))
        (Kstar (delta (blockAttr ℓ a) 1) Δstar) rfl hfeas
    have hbase := induced_sort ℓ hℓ
    have hpath := applyFrom_blockShift ℓ (Tuple.sort (frontKey ℓ)) hℓ hIn Lb
    refine ⟨Lf ++ Lb.map (blockShift ℓ), ?_, ?_⟩
    · simp [List.length_append, List.length_map, hLen', hLbLen]
    · have happ : applySwaps (Lf ++ Lb.map (blockShift ℓ)) =
          applyFrom (Tuple.sort (frontKey ℓ)) (Lb.map (blockShift ℓ)) := by
        have happ' : List.foldl (fun q k => q * adjSwap k) 1 Lf =
            Tuple.sort (frontKey ℓ) := by
          simpa [applySwaps] using hApply
        rw [applySwaps, applyFrom, List.foldl_append, happ']
      rw [happ]
      refine ⟨hpath.1, ?_⟩
      rw [hpath.2, hbase, hLb]
      exact hq

end SwapDistance
