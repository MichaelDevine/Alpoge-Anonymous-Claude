module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane

theorem core_arithmetic_eq_lem_18920 (hL : IsAbelianHeightsEqPred250) : IsPrimeZmodEqPred12 := by
  intro p _ v τ
  rw [← hL τ]
  have hd := discr_ne_zero_lem_16 τ
  have hD : 1728 * abelianHeightsDef_74 τ = abelianHeightsDef_246 τ ^ 3 - abelianHeightsDef_328 τ ^ 2 := by
    rw [abelianHeightsDef_74]
    ring
  simp only [absZmodDef_24, zmodDef_170]
  constructor
  · field_simp
    linear_combination (abelianHeightsDef_246 τ ^ 2 * zmodZmodDef_50 p v τ ^ 2) * hD
  · field_simp
    linear_combination (abelianHeightsDef_246 τ ^ 3 * abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ ^ 3) * hD

end Corollaries.CoreArithmeticNs172
