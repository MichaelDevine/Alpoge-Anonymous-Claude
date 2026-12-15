import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CardNormSum
import Proofs.CoreArithmetic.CoreArithmeticNs2522InjExists2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1718

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem CoreArithmeticNs24.absDef_314 (s : CoreArithmeticNs24 Ω W) (h : MatrixLinearNs1282 Ω) : MatrixLinearNs1282 W := by
  cases s with
  | translate S hS => exact matrix_det_eq_lem_116 h hS
  | rotate U hU => exact core_arithmetic_eq_of_matrix_det_lem_46 h hU
  | invert i => exact combinatorics_graph_prop_of_matrix_lem_26 h i

theorem norm_exists_of_matrix_lem_4 (h : MatrixLinearNs1282 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖CoreArithmeticNs1748 (Ω + S.map (↑)) c‖ = ‖CoreArithmeticNs1748 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
  obtain ⟨a, ha⟩ := (hT Ω h).polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 c
  exact ⟨a, by simp [ha]⟩

theorem norm_exists_of_matrix_det_lem_2 (h : MatrixLinearNs1282 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖CoreArithmeticNs1748 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖CoreArithmeticNs1748 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
  obtain ⟨a, ha⟩ := (hT Ω h).polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 c
  exact ⟨a, by simp [ha]⟩

theorem norm_exists_lem_80 (h : MatrixLinearNs1282 Ω) (i : ν) (c : V ν) :
    ∃ a, ‖CoreArithmeticNs1748 (matrixDetAbsDef i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖CoreArithmeticNs1748 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (core_arithmetic_prop_lem_1750 h i).polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using matrix_linear_lt_lem_98 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end CoreArithmeticNs2522
