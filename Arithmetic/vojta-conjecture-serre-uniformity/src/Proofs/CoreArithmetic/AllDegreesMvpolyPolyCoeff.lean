import Proofs.AbelianHeights.AllDegreesFieldTerm
import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362

namespace Arithmetic2.IntegralPoints.AllDegrees
open AllDegreesForm Module

def MvpolyPolyCoeffStruct10 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, B ≤ k ^ 2 ^ 406 ∧ ∀ (F : Type) [Field F] [NumberField F] (J : ℝ),
  B * fieldTerm F ≤ J → IsWittSubspaceNeZeroPred20 F (Fin 5) (Fin 2) 2 1 k B J

theorem finrank_log_le_lem_4 (F : Type) [Field F] [NumberField F] : finrankLogDef_14 F ≤ fieldTerm F := by
  have h : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55 :=
    le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) (pow_ne_zero _ two_ne_zero)
  exact (add_comm _ _).trans_le (add_le_add le_rfl h)

end Arithmetic2.IntegralPoints.AllDegrees
