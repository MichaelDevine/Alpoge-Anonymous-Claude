import Proofs.ComplexAnalytic.CoreArithmeticNs2522AnalyticEqDiff
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix230

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def coreArithmeticDef_1718 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem core_arithmetic_eq_lem_23194 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, matrix_linear_eq_lem_12170 h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem core_arithmetic_eq_lem_25280 (h : MatrixLinearNs1282 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ matrixMatrixDef_230 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := matrix_det_ne_zero_lem_84 h i
  have e : matrixMatrixDef_230 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [matrix_linear_eq_of_matrix_lem_254]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, matrix_linear_eq_lem_12170 h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem core_arithmetic_eq_zero_of_sum_lem_8 (h : MatrixLinearNs1282 W) (i : ν) (z : ν → ℂ) : matrixLinearDef_20 W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (exp_abs_sum_eq_lem_2.mul_left _) fun l => exp_norm_le_of_matrix_lem_34 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [matrixLinearDef_20, ← (coreArithmeticDef_1718 i).tsum_eq]
  refine ((coreArithmeticDef_1718 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((coreArithmeticDef_1718 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [coreArithmeticDef_1718, m.2]
    · simp [coreArithmeticDef_1718, hj]
  simp only [Function.comp_apply, e]
  rw [core_arithmetic_eq_lem_23194 h.1, matrix_linear_eq_lem_4958, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem core_arithmetic_eq_lem_25500 (h : MatrixLinearNs1282 W) (i : ν) (z : ν → ℂ) : matrixLinearDef_20 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * matrixLinearDef_20 (matrixDetAbsDef i W) (matrixMatrixDef_230 i W *ᵥ z) := by
  have h0 := matrix_det_ne_zero_lem_84 h i
  rw [core_arithmetic_eq_zero_of_sum_lem_8 h i, core_arithmetic_eq_zero_of_sum_lem_8 (combinatorics_graph_prop_of_matrix_lem_26 h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrixDetAbsDef i W *ᵥ x = matrixMatrixDef_230 i W *ᵥ W *ᵥ x := by
    have e := matrix_linear_eq_of_matrix_lem_260 W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, matrix_linear_eq_of_matrix_lem_254]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrixDetAbsDef i W i i = -1 / W i i := by simp [matrixDetAbsDef]
  have matrix_linear_eq_lem_9940 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have matrix_linear_eq_lem_662 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ matrixMatrixDef_230 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [core_arithmetic_eq_lem_25280 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, matrix_linear_eq_lem_9940, ← mulVec_smul, ← mulVec_add, matrix_linear_eq_of_matrix_lem_254, matrix_linear_eq_of_matrix_lem_254,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have matrix_linear_eq_lem_8308 := congrArg ex matrix_linear_eq_lem_662
  rw [matrix_linear_eq_lem_4958, matrix_linear_eq_lem_4958] at matrix_linear_eq_lem_8308
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * matrix_linear_eq_lem_8308

theorem core_arithmetic_prop_lem_1750 (h : MatrixLinearNs1282 W) (i : ν) :
    (matrixLinearDef_1172 i).MatrixLinearNs1850 W (matrixDetAbsDef i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := matrix_det_ne_zero_lem_84 h i
  refine ⟨one_div_ne_zero ?_, ⟨matrixMatrixDef_230 i W, ?_, matrix_linear_eq_lem_10798 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [matrix_det_eq_lem_268, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : core_arithmetic_eq_lem_118 2 (matrixLinearDef_1172 i).det_eq_lem_278 = 0 := by
      rw [show (matrixLinearDef_1172 i).det_eq_lem_278 = 0 from rfl]
      ext j <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem]
    have e1 : artinGaloisDef_132 ((matrixLinearDef_1172 i).map a).1 = artinGaloisDef_132 a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((matrixLinearDef_1172 i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [artinGaloisDef_132]
      · simp [artinGaloisDef_132, hj]
    have e2 : artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 W a + -(convex_measure_exists_lem_240 W a i ^ 2 / W i i) =
        artinGaloisDef_132 ((matrixLinearDef_1172 i).map a).1 ⬝ᵥ matrixMatrixDef_230 i W *ᵥ convex_measure_exists_lem_240 W a := by
      have matrix_linear_eq_lem_9940 : convex_measure_exists_lem_240 W a i = (W *ᵥ artinGaloisDef_132 a.1) i + a.2 i := rfl
      rw [core_arithmetic_eq_lem_25280 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, matrix_linear_eq_lem_9940, artinGaloisDef_132, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, mvpoly_poly_eq_lem_4, add_zero, CoreArithmeticNs1748, CoreArithmeticNs1748, matrix_linear_eq_lem_10798 h, core_arithmetic_eq_lem_25500 h i, ← e2, matrix_linear_eq_lem_4958]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_322]
    ring

end CoreArithmeticNs2522
