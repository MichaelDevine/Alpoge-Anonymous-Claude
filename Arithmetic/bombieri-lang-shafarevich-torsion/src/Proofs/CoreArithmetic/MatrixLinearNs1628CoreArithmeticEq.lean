import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.MatrixLinearNs1628DerivSumEq

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs1628
theorem core_arithmetic_eq_lem_4714 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.IsMvpolyPolyTotDegIffPred := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 O y matrix_linear_eventually_lem_124 ⟨yo, D', f, abs_ne_zero_lem_140⟩
  obtain ⟨n, ch⟩ := (matrixLinearDef_1116 k K fg σ y f.tb).2 z D polynomial_rings_iff_lem_218
  exact ⟨n, val_iff_lem_392 yo abs_ne_zero_lem_140 (ch D' f), fun π un p p0 => nat_deg_exists_lem matrix_linear_eventually_lem_124 f.dual abs_ne_zero_lem_140 un _ p p0 le_rfl⟩
end UniformPoints2.MatrixLinearNs1628
