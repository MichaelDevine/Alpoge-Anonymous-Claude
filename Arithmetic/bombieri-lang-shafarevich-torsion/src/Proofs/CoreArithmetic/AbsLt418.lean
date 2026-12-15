import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesExistsPart2
set_option autoImplicit false

theorem CanonicalHeights.P.abs_lt_lem_418 : CanonicalHeights.IsMatrixLinearExistsPred238 := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_exists_of_matrix_lem_2 t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩
