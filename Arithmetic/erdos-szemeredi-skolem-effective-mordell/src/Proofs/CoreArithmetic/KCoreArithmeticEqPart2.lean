import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.CoreArithmetic.KCoreArithmeticExists
import Proofs.MatrixLinear.KArtinGaloisEq

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

theorem core_arithmetic_eq_lem_7780 (e : AlgebraicNumbers →+* ℂ) : ∃ E : ℚ → AlgebraicNumbers, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => core_arithmetic_exists_lem_1240 e (PolynomialRingsNs1402.matrix_linear_eq_lem_9814 t)
  exact ⟨E, hE⟩

end CoreArithmeticNs1650.K

end
