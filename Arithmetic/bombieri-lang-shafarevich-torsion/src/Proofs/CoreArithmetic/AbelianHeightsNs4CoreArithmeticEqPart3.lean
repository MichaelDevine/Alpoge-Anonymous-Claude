import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2020MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2020MatrixIff8
import Proofs.CoreArithmetic.MatrixLinearNs2020CoreArithmeticEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

theorem core_arithmetic_eq_lem_6852 : MatrixLinearNs2020 := by
  intro g k Γ X U ν top h_step_hyp_23374 hU
  obtain ⟨e, he, hW⟩ := complex_analytic_iff_of_submodule_lem X.absDef_314 _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, h_step_hyp_13926⟩ := MatrixLinearNs2020.matrix_linear_eq_zero_of_submodule_lem_10 he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := MatrixLinearNs2020.mvpoly_poly_exists_lem_122 X.absDef_314 (y := linear_recurrence_eq_of_computable_lem u) fun l hl =>
    hu (core_arithmetic_iff_lem_522.2 ⟨l, inj_eq_lem_148 (by rw [hl, core_arithmetic_iff_lem_200])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (polynomial_rings_ne_zero_of_matrix_abs_lem m - e (polynomial_rings_ne_zero_of_matrix_abs_lem m)) = polynomial_rings_ne_zero_of_matrix_abs_lem m₁ ∧ (δ : ℝ) • e (polynomial_rings_ne_zero_of_matrix_abs_lem m) = polynomial_rings_ne_zero_of_matrix_abs_lem m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [PolynomialRingsNs1402.matrix_linear_lt_lem_124, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero h_step_hyp_23374 δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (linear_recurrence_eq_of_computable_lem l - e (linear_recurrence_eq_of_computable_lem l)) = polynomial_rings_ne_zero_of_matrix_abs_lem m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (linear_recurrence_eq_of_computable_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem m := by
    intro l hl
    obtain ⟨m, rfl⟩ := core_arithmetic_iff_lem_522.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [core_arithmetic_iff_lem_200]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    MatrixLinearNs2020.core_arithmetic_eq_lem_16162 X.absDef_314 he _ h₁ h₂ parts, fun x v core_arithmetic_eq_lem_15176 hx => ?_⟩
  · have matrixDef_284 : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem u)
    simp only [map_smul, h_step_hyp_13926, smul_zero, sub_zero, smul_inv_smul₀ matrixDef_284, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.1 hx
    obtain ⟨m₀, rfl⟩ := core_arithmetic_iff_lem_522.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 core_arithmetic_eq_lem_15176
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = polynomial_rings_ne_zero_of_matrix_abs_lem m₁ := by
      rw [← hm₁, ← core_arithmetic_iff_lem_200, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (inj_mem_lem_12 m₁)) 0
    simp only [mvpoly_poly_eq_lem_4, core_arithmetic_iff_lem_200, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), zero_mul]

end CoreArithmeticNs2522.AbelianHeightsNs4
