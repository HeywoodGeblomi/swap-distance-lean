/-
Concrete Pareto dominance and peel layers, discharging the abstract lock and layer
hypotheses of `SwapDistance/Gated.lean`.

Conventions follow fbs-gyro-pipeline (`fbs_gyro/oracle.py`, `weakly_dominates`): lower is
better in every column; row `q` dominates row `p` when `q ≤ p` in every column and `q < p`
in at least one. Identical points are incomparable and share a layer. Layer `1` is the
undominated front, and `layer(v) = 1 + max layer of v's dominators` (longest-chain depth).
-/

module

public import SwapDistance.Gated
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SwapDistance

variable {n d : ℕ} {α : Type*} [LinearOrder α]

/-- Pareto dominance, lower is better: `q ≤ p` in every column and `q < p` in one. -/
def Dominates (q p : Fin d → α) : Prop :=
  (∀ c, q c ≤ p c) ∧ ∃ c, q c < p c

instance : DecidableRel (Dominates (d := d) (α := α)) := fun q p => by
  unfold Dominates
  infer_instance

theorem dominates_irrefl (p : Fin d → α) : ¬ Dominates p p :=
  fun ⟨_, _, h⟩ => lt_irrefl _ h

theorem dominates_trans {p q r : Fin d → α} (h1 : Dominates p q) (h2 : Dominates q r) :
    Dominates p r := by
  obtain ⟨c, hc⟩ := h1.2
  exact ⟨fun c => (h1.1 c).trans (h2.1 c), c, hc.trans_le (h2.1 c)⟩

/-- Identical points are incomparable. -/
theorem not_dominates_of_eq {p q : Fin d → α} (h : p = q) : ¬ Dominates p q := by
  subst h
  exact dominates_irrefl p

/-- The locks of a point set: row `u` must be ranked before row `v` when it dominates it. -/
def domLock (pts : Fin n → Fin d → α) (u v : Fin n) : Prop :=
  Dominates (pts u) (pts v)

instance (pts : Fin n → Fin d → α) : DecidableRel (domLock pts) := fun u v => by
  unfold domLock
  infer_instance

theorem domLock_irrefl (pts : Fin n → Fin d → α) (u : Fin n) : ¬ domLock pts u u :=
  dominates_irrefl _

theorem domLock_trans (pts : Fin n → Fin d → α) (u v w : Fin n) :
    domLock pts u v → domLock pts v w → domLock pts u w :=
  dominates_trans

/-- Rows that dominate `v`. -/
def dominators (pts : Fin n → Fin d → α) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => domLock pts u v

@[simp] lemma mem_dominators {pts : Fin n → Fin d → α} {u v : Fin n} :
    u ∈ dominators pts v ↔ domLock pts u v := by
  simp [dominators]

lemma dominators_card_lt {pts : Fin n → Fin d → α} {u v : Fin n} (h : domLock pts u v) :
    (dominators pts u).card < (dominators pts v).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨u, mem_dominators.2 h, ?_⟩
  · intro w hw
    exact mem_dominators.2 (domLock_trans pts w u v (mem_dominators.1 hw) h)
  · rw [mem_dominators]
    exact domLock_irrefl pts u

/-- Peel layer (longest-chain depth): `1 + max layer of v's dominators`, and `1` when
`v` is undominated. -/
def peel (pts : Fin n → Fin d → α) (v : Fin n) : ℕ :=
  1 + (dominators pts v).attach.sup fun u => peel pts u.1
termination_by (dominators pts v).card
decreasing_by exact dominators_card_lt (mem_dominators.1 u.2)

theorem peel_eq (pts : Fin n → Fin d → α) (v : Fin n) :
    peel pts v = 1 + (dominators pts v).sup (peel pts) := by
  rw [peel, Finset.sup_attach]

theorem one_le_peel (pts : Fin n → Fin d → α) (v : Fin n) : 1 ≤ peel pts v := by
  rw [peel_eq]
  exact Nat.le_add_right _ _

/-- Dominance forces a strictly smaller layer: the peel layers are `LayerCompat`. -/
theorem peel_layerCompat (pts : Fin n → Fin d → α) : LayerCompat (domLock pts) (peel pts) := by
  intro u v huv
  have h := Finset.le_sup (f := peel pts) (mem_dominators.2 huv)
  rw [peel_eq pts v]
  omega

/-- Layer `1` is exactly the undominated rows. -/
theorem peel_eq_one_iff (pts : Fin n → Fin d → α) (v : Fin n) :
    peel pts v = 1 ↔ ∀ u, ¬ domLock pts u v := by
  constructor
  · intro h u huv
    have := peel_layerCompat pts u v huv
    have := one_le_peel pts u
    omega
  · intro h
    have hempty : dominators pts v = ∅ := by
      ext u
      simpa using h u
    rw [peel_eq, hempty, Finset.sup_empty]
    rfl

/-- Every row above layer `1` has a dominator exactly one layer up. -/
theorem exists_dominator_peel_pred (pts : Fin n → Fin d → α) (v : Fin n)
    (hv : 1 < peel pts v) : ∃ u, domLock pts u v ∧ peel pts u + 1 = peel pts v := by
  have hne : (dominators pts v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [peel_eq, he, Finset.sup_empty] at hv
    exact lt_irrefl _ hv
  obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ hne (peel pts)
  refine ⟨u, mem_dominators.1 hu, ?_⟩
  rw [peel_eq pts v, hsup]
  omega

/-- Identical points share a layer. -/
theorem peel_eq_of_eq (pts : Fin n → Fin d → α) {u v : Fin n} (h : pts u = pts v) :
    peel pts u = peel pts v := by
  have hd : dominators pts u = dominators pts v := by
    ext w
    simp [domLock, h]
  rw [peel_eq pts u, peel_eq pts v, hd]

/-- The `T_front` key on peel layers is `0` exactly on the undominated rows. -/
theorem frontKey_peel_eq_zero_iff (pts : Fin n → Fin d → α) (v : Fin n) :
    frontKey (peel pts) v = 0 ↔ ∀ u, ¬ domLock pts u v := by
  rw [← peel_eq_one_iff]
  have := one_le_peel pts v
  by_cases h : 1 < peel pts v
  · simp only [frontKey, h, ite_true]
    omega
  · simp only [frontKey, h, ite_false]
    exact ⟨fun _ => by omega, fun _ => trivial⟩

/-! ### End-to-end corollaries for a concrete point set -/

section EndToEnd

variable (pts : Fin n → Fin d → α)

/-- Theorem A on peel layers (`T_layers`). -/
theorem pareto_A_layers (σ : Equiv.Perm (Fin n)) :
    InTier (peel pts) (gate (peel pts) σ) ∧
    (∀ τ, InTier (peel pts) τ →
      kdist σ τ = kdist σ (gate (peel pts) σ) + kdist (gate (peel pts) σ) τ) ∧
    (∀ π, InTier (peel pts) π →
      (∀ τ, InTier (peel pts) τ → kdist σ τ = kdist σ π + kdist π τ) →
      π = gate (peel pts) σ) ∧
    kdist σ (gate (peel pts) σ) = (crossInv (peel pts) σ).card ∧
    IsLeast {k | ∃ τ, InTier (peel pts) τ ∧ kdist σ τ = k} (crossInv (peel pts) σ).card :=
  A_T_layers (peel pts) σ

/-- Theorem A on the undominated front (`T_front`). -/
theorem pareto_A_front (σ : Equiv.Perm (Fin n)) :
    InTier (frontKey (peel pts)) (gate (frontKey (peel pts)) σ) ∧
    (∀ τ, InTier (frontKey (peel pts)) τ →
      kdist σ τ = kdist σ (gate (frontKey (peel pts)) σ) +
        kdist (gate (frontKey (peel pts)) σ) τ) ∧
    (∀ π, InTier (frontKey (peel pts)) π →
      (∀ τ, InTier (frontKey (peel pts)) τ → kdist σ τ = kdist σ π + kdist π τ) →
      π = gate (frontKey (peel pts)) σ) ∧
    kdist σ (gate (frontKey (peel pts)) σ) = (crossInv (frontKey (peel pts)) σ).card ∧
    IsLeast {k | ∃ τ, InTier (frontKey (peel pts)) τ ∧ kdist σ τ = k}
      (crossInv (frontKey (peel pts)) σ).card :=
  A_T_front (peel pts) σ

/-- Theorem B (convexity) for the dominance order of a point set. -/
theorem pareto_B_convex {σ τ : Equiv.Perm (Fin n)} (hσ : LinExt (domLock pts) σ)
    (hτ : LinExt (domLock pts) τ) :
    (∀ ρ, kdist σ ρ + kdist ρ τ = kdist σ τ → LinExt (domLock pts) ρ) ∧
    (∀ L, IsGeodesic σ τ L → ∀ k, LinExt (domLock pts) (applyFrom σ (L.take k))) :=
  B_linExt_convex hσ hτ

/-- Theorem C with concrete dominance locks and peel layers: no hypotheses left. -/
theorem pareto_C {σ : Equiv.Perm (Fin n)} (hσ : LinExt (domLock pts) σ) :
    (LinExt (domLock pts) (gate (frontKey (peel pts)) σ) ∧
      InTier (frontKey (peel pts)) (gate (frontKey (peel pts)) σ)) ∧
    (InTier (peel pts) (gate (peel pts) σ) ∧
      ∀ p, InTier (peel pts) p → LinExt (domLock pts) p) ∧
    (∀ L, IsGeodesic σ (gate (frontKey (peel pts)) σ) L →
      ∀ k, LinExt (domLock pts) (applyFrom σ (L.take k))) ∧
    (∀ L, IsGeodesic σ (gate (peel pts) σ) L →
      ∀ k, LinExt (domLock pts) (applyFrom σ (L.take k))) :=
  C_lock_preserving_retraction (peel_layerCompat pts) hσ

/-- Decomposition with concrete dominance locks and peel layers. -/
theorem pareto_layer_distance_decomp (σ : Equiv.Perm (Fin n)) :
    kdist σ (gate (peel pts) σ) =
      (brokenLocks (domLock pts) σ).card + (buryingInv (domLock pts) (peel pts) σ).card ∧
    IsLeast {k | ∃ τ, InTier (peel pts) τ ∧ kdist σ τ = k}
      ((brokenLocks (domLock pts) σ).card + (buryingInv (domLock pts) (peel pts) σ).card) :=
  layer_distance_decomp (peel_layerCompat pts) σ

/-- Sandwich with concrete dominance locks and peel layers. -/
theorem pareto_LP_distance_sandwich (σ : Equiv.Perm (Fin n)) :
    (∀ τ, LinExt (domLock pts) τ → (brokenLocks (domLock pts) σ).card ≤ kdist σ τ) ∧
    (LinExt (domLock pts) (gate (peel pts) σ) ∧
      kdist σ (gate (peel pts) σ) =
        (brokenLocks (domLock pts) σ).card + (buryingInv (domLock pts) (peel pts) σ).card) ∧
    ∃ m, IsLeast {k | ∃ τ, LinExt (domLock pts) τ ∧ kdist σ τ = k} m ∧
      (brokenLocks (domLock pts) σ).card ≤ m ∧
      m ≤ (brokenLocks (domLock pts) σ).card + (buryingInv (domLock pts) (peel pts) σ).card :=
  LP_distance_sandwich (peel_layerCompat pts) σ

/-- The 231 characterization for a point set: `d(σ, L(P))` exists, and it exceeds
`BrokenLocks(σ)` iff `σ` has a 231 sandwich; otherwise it equals `BrokenLocks(σ)`. -/
theorem pareto_tax_pos_iff_sandwich231 (σ : Equiv.Perm (Fin n)) :
    ∃ m, IsLeast {k | ∃ τ, LinExt (domLock pts) τ ∧ kdist σ τ = k} m ∧
      ((brokenLocks (domLock pts) σ).card < m ↔ Sandwich231 (domLock pts) σ) ∧
      (¬ Sandwich231 (domLock pts) σ → m = (brokenLocks (domLock pts) σ).card) := by
  obtain ⟨-, -, m, hm, -, -⟩ := pareto_LP_distance_sandwich pts σ
  exact ⟨m, hm, LP_distance_gt_broken_iff_sandwich231 (domLock_irrefl pts)
    (domLock_trans pts) σ hm⟩

end EndToEnd

/-- The real-valued case, `Fin d → ℝ` rows: dominance gives a strictly smaller peel layer. -/
theorem real_peel_layerCompat (pts : Fin n → Fin d → ℝ) :
    LayerCompat (domLock pts) (peel pts) :=
  peel_layerCompat pts

end SwapDistance
