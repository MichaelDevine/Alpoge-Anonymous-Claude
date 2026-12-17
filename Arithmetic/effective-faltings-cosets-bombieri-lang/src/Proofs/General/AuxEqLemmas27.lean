module

public import Proofs.General.AuxLemmas1091

@[expose] public section

namespace AuxNs3019

private lemma aux_eq_lem_12936 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, auxDef_12662 M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, auxDef_12662 M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma aux_eq_lem_6234 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, auxDef_12662 M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : auxDef_12662 M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem aux_lem_26535 : auxDef_938 := by
  intro M₀ h_step_7816
  have hM := h_step_7816 M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := aux_eq_lem_12936 hM (x + y)
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := aux_eq_lem_12936 hM x
    obtain ⟨w, hw, hw0⟩ := aux_eq_lem_12936 hM y
    exact ⟨u, v, w, hu, aux_sym_6589, hw, by rw [hu0, aux_sym_10642, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, aux_sym_6589, hw, h⟩
    rw [aux_eq_lem_6234 hM hu,
      aux_eq_lem_6234 hM aux_sym_6589,
      aux_eq_lem_6234 hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end AuxNs3019
