module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField13

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs6575

open WeierstrassCurve

private lemma aux_eq_lem_15734 (g₂ g₃ : ℂ) :
    (weierstrassDef_71 (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [weierstrassDef_71, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma eq_zero_of_complex_lem_174 (g₂ g₃ : ℂ) : (weierstrassDef_71 (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [weierstrassDef_71, WeierstrassCurve.b₂]

private lemma aux_lem_8786 (Λ : PeriodPair) :
    weierstrassComplexDef_10 (weierstrassDef_71 (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [weierstrassDef_71, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma weierstrass_of_complex_lem_5 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (weierstrassDef_71 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [weierstrassDef_71]
  linear_combination h / 4

theorem aux_lem_22078 : auxDef_3756 := by
  intro h_step_26352 Λ z n hΔ hz hnz
  have h_step_32848 : (weierstrassDef_71 (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [aux_eq_lem_15734]; exact hΔ
  have heq := weierstrass_of_complex_lem_5 Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero h_step_32848).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, aux_sym_5181, hx⟩ := h_step_26352 _ Λ (aux_lem_8786 Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, aux_sym_5181, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [eq_zero_of_complex_lem_174, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((aux_sym_5181 z).1 hφ) hz
  | some x' y' h' =>
    rw [hφ] at hxz hnφ
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hxz
    subst hxz
    rcases Affine.Y_eq_of_X_eq heq h'.1 rfl with hy | hy
    · subst hy
      exact hnφ
    · have hP : (Affine.Point.some _ _ hns) = -Affine.Point.some _ _ h' := by
        simp only [Affine.Point.neg_some, hy]
      rw [hP, smul_neg, hnφ, neg_zero]

end AuxNs3019.AuxNs6114.AuxNs6575
