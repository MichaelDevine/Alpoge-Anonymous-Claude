import Proofs.AbelianHeights.CoreArithmeticNs190LogCoprimeLt
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_eq_lem_17488 : IsAbelianHeightsLePred52 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := discr_abs_le_lem_18 F
  unfold discrLogAbsDef_6 at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end Arithmetic2.E.CoreArithmeticNs190
