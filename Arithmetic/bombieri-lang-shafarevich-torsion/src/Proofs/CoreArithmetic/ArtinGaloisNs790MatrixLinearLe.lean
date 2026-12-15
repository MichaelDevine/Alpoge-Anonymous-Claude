import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Mathlib

set_option linter.unusedSectionVars false
namespace ArtinGaloisNs790

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace CoreArithmeticNs188

omit [IsUltrametricDist Ω] in
theorem matrix_linear_le_lem_16 {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end CoreArithmeticNs188

open CoreArithmeticNs188
end ArtinGaloisNs790
