module
public import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights798

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

open WeierstrassCurve

private lemma abelian_heights_eq_lem_3078 (g₂ g₃ : ℂ) :
    (abelianHeightsDef_798 (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [abelianHeightsDef_798, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma abelian_heights_eq_zero_lem_240 (g₂ g₃ : ℂ) : (abelianHeightsDef_798 (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [abelianHeightsDef_798, WeierstrassCurve.b₂]

private lemma abelian_heights_prop_lem_192 (Λ : PeriodPair) :
    IsAbelianHeightsEqPred336 (abelianHeightsDef_798 (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [abelianHeightsDef_798, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma deriv_prop_lem_40 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (abelianHeightsDef_798 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [abelianHeightsDef_798]
  linear_combination h / 4

theorem abelian_heights_ne_zero_lem_266 : IsAbelianHeightsEqPred312 := by
  intro h_subset_hyp_140 Λ z n hΔ hz hnz
  have h_step_hyp_37200 : (abelianHeightsDef_798 (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [abelian_heights_eq_lem_3078]; exact hΔ
  have heq := deriv_prop_lem_40 Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero h_step_hyp_37200).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, det_exists_lem_30, hx⟩ := h_subset_hyp_140 _ Λ (abelian_heights_prop_lem_192 Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, det_exists_lem_30, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [abelian_heights_eq_zero_lem_240, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((det_exists_lem_30 z).1 hφ) hz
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

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
