import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812

set_option autoImplicit false
namespace UniformBounds.CoreArithmeticNs3646
theorem polynomial_rings_eq_lem_5954 : UniformBounds.IsPolynomialRingsEqPred1440 := by
  intro core_arithmetic_lt_lem_330 polynomial_rings_iff_lem_290 k _ _ _ N δ d
  choose μ hμ using core_arithmetic_lt_lem_330 k N
  obtain ⟨B, hB⟩ := polynomial_rings_iff_lem_290 μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨i, e, l, matrix_linear_eq_lem_2250, n⟩ := c Z IsConvexMeasureExistsPred82
  exact ⟨i, matrix_linear_eq_lem_2250.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z matrix_linear_eq_lem_2250 e' h)⟩
end UniformBounds.CoreArithmeticNs3646
