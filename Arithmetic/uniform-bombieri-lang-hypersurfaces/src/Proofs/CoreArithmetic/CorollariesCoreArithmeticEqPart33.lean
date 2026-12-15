module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEqPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real

theorem core_arithmetic_eq_lem_10948 (τ : ℍ) : abelianHeightsDef_192 τ = matrixLinearDef_820 τ 1 one_ne_zero := by
  simp [abelianHeightsDef_192, matrixLinearDef_820]

theorem core_arithmetic_eq_lem_5230 (τ : ℍ) : abelianHeightsDef_246 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [abelianHeightsDef_246, core_arithmetic_eq_lem_10948, zeta_lseries_eq_lem_6]
  ring

theorem discr_eq_lem_38 (τ : ℍ) : abelianHeightsDef_328 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [abelianHeightsDef_328, core_arithmetic_eq_lem_10948, zeta_lseries_eq_lem_32]
  ring

theorem discr_eq_lem_68 (τ : ℍ) :
    abelianHeightsDef_74 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [abelianHeightsDef_74, core_arithmetic_eq_lem_5230, discr_eq_lem_38, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem discr_ne_zero_lem_16 (τ : ℍ) : abelianHeightsDef_74 τ ≠ 0 := by
  rw [discr_eq_lem_68]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end Corollaries
