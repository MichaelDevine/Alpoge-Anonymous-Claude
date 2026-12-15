import Proofs.CoreArithmetic.CoreArithmeticNs3638CoreArithmeticStruct238

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem core_arithmetic_eq_lem_7310 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    suppCoeffDef 4 Ω (4 • (a + polynomial_rings_ne_zero_of_matrix_abs_lem l)) = ex (256 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) • suppCoeffDef 4 Ω (4 • a) := by
  have e1 : 4 • polynomial_rings_ne_zero_of_matrix_abs_lem l = polynomial_rings_ne_zero_of_matrix_abs_lem (4 • l) := by
    ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.complex_analytic_eq_lem_546 (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (polynomial_rings_ne_zero_of_matrix_abs_lem l),
    matrix_linear_eq_lem_10952, matrix_linear_eq_lem_4620]
  congr 2
  push_cast; ring

theorem core_arithmetic_eq_lem_9720 (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) 4) : ComplexAnalyticNs154 Ω 256 fun a => suppCoeffDef 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (IsConvexMeasureExistsPred2 b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have h_eq_hyp_2928 : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [suppCoeffDef]
  rw [h_eq_hyp_2928, e, Prod.smul_fst, matrix_linear_eq_lem_558, matrix_linear_eq_lem_5394, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
