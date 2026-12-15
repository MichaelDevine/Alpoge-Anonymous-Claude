import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

theorem polynomial_rings_eq_lem_5276 : IsMvpolyPolyMatrixExistsPred56 := fun g => ⟨wittSubspaceDef_174 g 2, by
  unfold wittSubspaceDef_174
  positivity, fun _ h _ _ => complex_analytic_eq_of_mvpoly_poly_lem_18 h two_ne_zero even_two⟩

theorem core_arithmetic_eq_lem_19734 : IsMatrixExistsPred238 := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := MatrixLinearNs1282.polynomial_rings_prop_lem_1754 h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := convex_measure_eq_lem_4886 (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := convex_measure_eq_lem_4886 (M := 2) h a'
  obtain ⟨l, hl⟩ := convex_measure_exists_lem_356 h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [matrixMatrixDef_128, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * coreArithmeticDef_2526 b) (mul_ne_zero d₀ (matrix_linear_ne_zero_lem_362 _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, matrix_linear_eq_lem_5394]
  rfl

end CoreArithmeticNs2522
