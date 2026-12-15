import Proofs.MatrixLinear.CoreArithmeticNs2522ExpNormLe
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardLt10

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g N : ℕ}

private theorem matrix_linear_eq_lem_7446 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * term Ω b l =
      ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, matrix_linear_eq_lem_12612 h.1, ← mul_assoc, ← matrix_linear_eq_lem_4958, neg_add_cancel, matrix_linear_ne_zero_lem_322, one_mul]

private theorem core_arithmetic_eq_of_matrix_lem_444 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) N) :
    derivAbsDef_20 N (Ω, convex_measure_exists_lem_240 Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * coreArithmeticDef_2526 b * matrixDef_10 N Ω a b none := by
  simp only [matrix_linear_eq_lem_2634 (P := (Ω, convex_measure_exists_lem_240 Ω a)) h, Pi.smul_apply, smul_eq_mul, matrixDef_430, matrixAbsDef_4, matrix_linear_eq_lem_7446 h, matrixDef_10,
    of_apply, exp_norm_sum_eq_lem, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem core_arithmetic_eq_of_matrix_lem_238 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) N)
    (j : Fin g) : derivAbsDef_20 N (Ω, convex_measure_exists_lem_240 Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * coreArithmeticDef_2526 b * (matrixDef_10 N Ω a b (some j) - a.1 j * matrixDef_10 N Ω a b none) := by
  have e : ∑' l, IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l j * term Ω (a + IsConvexMeasureExistsPred2 b) l =
      mvpoly_poly_ideal_eq_zero_lem_10 Ω (a + IsConvexMeasureExistsPred2 b) (some j) - a.1 j * mvpoly_poly_ideal_eq_zero_lem_10 Ω (a + IsConvexMeasureExistsPred2 b) none := by
    rw [exp_norm_sum_eq_lem, exp_norm_sum_eq_lem, ← tsum_mul_left, ← (norm_eq_lem_54 h.2 _ _).of_norm.tsum_sub
      ((norm_eq_lem_54 h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [IsIdealCardAbsExistsPred, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [matrix_linear_eq_lem_2634 (P := (Ω, convex_measure_exists_lem_240 Ω a)) h, Pi.smul_apply, smul_eq_mul, matrixDef_430, matrixAbsDef_4, matrix_linear_eq_lem_7446 h, matrixDef_10,
    of_apply, ite_true, mul_left_comm (IsIdealCardAbsExistsPred _ _ _), tsum_mul_left, e]
  ring

theorem norm_prod_le_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : MatrixLinearNs1568 (Fin g) N, matrixDef_362 N Ω (convex_measure_exists_lem_240 Ω a) b = d * coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem N Ω a b) ∧
      ∀ f, detDef_32 N f (Ω, convex_measure_exists_lem_240 Ω a) = d ^ (g + 1) * (∏ i, coreArithmeticDef_2526 (f i)) * tangent_2 N Ω a f := by
  refine ⟨ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [diff_exp_norm_eq_lem_2, convex_measure_exists_lem_240, dotProduct_add, matrix_linear_eq_lem_3812, neg_im, add_im, ofReal_im, add_zero, matrix_linear_eq_lem_8408,
      matrix_linear_eq_lem_12622, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact core_arithmetic_eq_of_matrix_lem_444 h a b
  · rw [detDef_32, tangent_2, show ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) ^ (g + 1) * ∏ i, coreArithmeticDef_2526 (f i) =
      ∏ i, ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * coreArithmeticDef_2526 (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [core_arithmetic_nonempty_lem] using core_arithmetic_eq_of_matrix_lem_444 h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, core_arithmetic_eq_of_matrix_lem_238 h]
      ring

theorem exp_norm_exists_lem_12 (hN : 2 * coreArithmeticDef_1530 g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : MatrixStruct36 g, CombinatoricsGraphNs10 P.1 →
      ∃ f, c * Real.exp (-(r * matrixSumMatrixDef_2 P.1)) ≤ ‖detDef_32 N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < coreArithmeticDef_1530 g := by
    unfold coreArithmeticDef_1530
    positivity
  have hN' : 2 * (coreArithmeticDef_1530 g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (card_lt_lem_10 g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := norm_prod_le_of_matrix_lem (N := N) hP.absDef_314 a
  obtain ⟨f, hf⟩ := hP.exp_norm_le_lem_8 (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖detDef_32 N f P‖ = ‖d‖ ^ (g + 1) * ‖detMatrixDef P.1 fun i => a + IsConvexMeasureExistsPred2 (f i)‖ := by
    have e₁ : tangent_2 N P.1 a f = (∏ i, ex (sym (IsConvexMeasureExistsPred2 (f i)) a)) * detMatrixDef P.1 fun i => a + IsConvexMeasureExistsPred2 (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, convex_measure_exists_lem_240 P.1 a) by rw [← hE, ha], hd, e₁]
    simp [coreArithmeticDef_2526, matrix_linear_eq_lem_3812, diff_exp_norm_eq_lem_2]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end CoreArithmeticNs2522
