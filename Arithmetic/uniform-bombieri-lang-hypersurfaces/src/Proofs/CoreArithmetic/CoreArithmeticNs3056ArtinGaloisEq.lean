import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.CoreArithmeticNs3056MatrixLinearNs2886
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3056

theorem artin_galois_eq_lem_7100 : UniformBounds.IsPolynomialRingsExistsPred436 := by
  intro F K _ _ _ _ _ κ _ _ z D polynomial_rings_iff_lem_218 O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := matrix_linear_prop_of_matrix_lem polynomial_rings_iff_lem_218.tb polynomial_rings_iff_lem_218.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end UniformBounds.CoreArithmeticNs3056
