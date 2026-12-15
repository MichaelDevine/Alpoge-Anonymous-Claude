import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.CoreArithmeticNs1822OneMatrixDetSum
import Proofs.PolynomialRings.PolynomialRingsAlgNsAlgCoreArithmeticEq

set_option autoImplicit false

theorem ProjectiveVarieties.B.CoreArithmeticNs1822.card_eq_lem_12 : ProjectiveVarieties.B.CoreArithmeticNs1822.ConvexMeasureNs32 := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 polynomial_rings_lt_lem_158 h Q CoreArithmeticNs3418
  obtain ⟨s, f, f1, f2⟩ := ProjectiveVarieties.PolynomialRingsAlgNs.IsMvpolyPolySuppLePred16 h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w polynomial_rings_lt_lem_158).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left CoreArithmeticNs3418 _))))).resolve_right (pow_ne_zero _ polynomial_rings_lt_lem_158)

theorem ProjectiveVarieties.B.core_arithmetic_eq_lem_10168 : ProjectiveVarieties.B.PolynomialRingsStruct298 → ProjectiveVarieties.B.CombinatoricsGraphNs12 → ProjectiveVarieties.B.IsPolynomialRingsEqPred274 := fun o => ProjectiveVarieties.B.CoreArithmeticNs1822.matrix_linear_prop_of_matrix_lem o.val_fld_5356 o.val_fld_4424 o.polynomial_rings_le_lem_78 o.val_fld_5140 o.cramer ProjectiveVarieties.B.CoreArithmeticNs1822.card_eq_lem_12
