import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs216CardLeMvpoly
import Proofs.ConvexMeasure.ConvexMeasureNs2034AbsNeZero

set_option autoImplicit false

theorem ProjectiveVarieties.core_arithmetic_eq_lem_7406 : ProjectiveVarieties.CoreArithmeticNs14 → ProjectiveVarieties.ArtinGaloisNs1422 := fun _ _ _ _ u Δ h => by
  simp only [ProjectiveVarieties.MatrixLinearNs216.core_arithmetic_eq_lem_76]
  exact ProjectiveVarieties.ConvexMeasureNs2034.null u Δ h
