module
public import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq

@[expose] public section

namespace Corollaries

theorem abelian_heights_eq_lem_2616 (hF : IsAbelianHeightsExistsPred152) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁) (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (a * z) := by
  classical
  have hs := surj_prop_lem_78 hF hL₁
  have key : ∀ z w, matrixMatrixDef_236 W₁ L₁ z = matrixMatrixDef_236 W₁ L₁ w →
      matrixMatrixDef_236 W₂ L₂ (a * z) = matrixMatrixDef_236 W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← abelian_heights_iff_lem_158 hF hL₁]
      have e := core_arithmetic_eq_of_matrix_lem_88 hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (abelian_heights_iff_lem_158 hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := core_arithmetic_eq_of_matrix_lem_88 hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, matrixMatrixDef_236 W₂ L₂ (a * Function.surjInv hs (matrixMatrixDef_236 W₁ L₁ z)) =
      matrixMatrixDef_236 W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ matrixMatrixDef_236 W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(abelian_heights_iff_lem_158 hF hL₁ 0).2 (zero_mem _), mul_zero,
      (abelian_heights_iff_lem_158 hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← core_arithmetic_eq_of_matrix_lem_88 hF hL₁, hΨ, hΨ, hΨ, mul_add, core_arithmetic_eq_of_matrix_lem_88 hF hL₂]

end Corollaries
