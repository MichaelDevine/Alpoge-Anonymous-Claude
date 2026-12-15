module
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEqPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem core_arithmetic_eq_lem_14014 (τ : ℍ) : matrixLinearDef_820 τ 1 one_ne_zero = abelianHeightsDef_192 τ := by
  unfold matrixLinearDef_820 abelianHeightsDef_192
  congr 1
  exact one_mul _

private theorem core_arithmetic_eq_lem_22378 (τ : ℍ) :
    abelianHeightsDef_246 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [abelianHeightsDef_246, ← core_arithmetic_eq_lem_14014, zeta_lseries_eq_lem_6]
  field_simp

private theorem core_arithmetic_eq_lem_23892 (τ : ℍ) :
    abelianHeightsDef_328 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [abelianHeightsDef_328, ← core_arithmetic_eq_lem_14014, zeta_lseries_eq_lem_32]
  field_simp

private theorem discr_eq_lem_64 (τ : ℍ) :
    abelianHeightsDef_74 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [abelianHeightsDef_74, core_arithmetic_eq_lem_22378, core_arithmetic_eq_lem_23892,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem core_arithmetic_ne_zero_lem_430 : IsAbelianHeightsEqPred250 := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [zmodDef_170, discr_eq_lem_64, core_arithmetic_eq_lem_22378, discrMatrixDef, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end Corollaries
