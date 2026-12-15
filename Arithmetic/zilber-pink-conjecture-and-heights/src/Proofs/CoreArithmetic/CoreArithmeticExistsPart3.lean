import Proofs.CoreArithmetic.CoreArithmeticNs2088SchemesCurvesNs36

theorem CoreArithmeticNs2088.core_arithmetic_exists_lem_502 (h : ZetaLSeriesNs26.CoreArithmeticNs2660) (S : PureShimura.WittSubspaceNs1120) : PureShimura.IsPolynomialRingsEqPred S := CoreArithmeticNs2088.core_arithmetic_eq_lem_17468 ⟨h.schemesCurvesDef_654, h.ch⟩ S
theorem CoreArithmeticNs2088.norm_le_lem_740 (h : ZetaLSeriesNs26.CoreArithmeticNs2660) : ∃ S, PureShimura.IsPolynomialRingsEqPred S :=
  Nonempty.elim (CoreArithmeticNs2088.core_arithmetic_eq_lem_7308 ⟨h.schemesCurvesDef_654, h.ch⟩) fun S => ⟨S, CoreArithmeticNs2088.core_arithmetic_exists_lem_502 h S⟩
