import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504)

private theorem core_arithmetic_le_lem_3346 {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    absDef_16 η' - absDef_16 η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold absDef_16
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem core_arithmetic_le_lem_3084 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : absDef_16 η ≤ η := by
  have h := core_arithmetic_le_lem_3346 le_rfl h0 h1
  simpa [absDef_16] using h

section Bounds
variable [K : ConvexMeasureSitesNs] {n a : ℕ} {s : Sc}

private theorem core_arithmetic_le_lem_5486 [hn : ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ coeff_abs_eq_zero_lem s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold ConvexMeasureSitesNs.T
  gcongr

private theorem core_arithmetic_le_lem_5716 [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ coeff_abs_eq_zero_lem s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [core_arithmetic_le_lem_5486 h]

private theorem core_arithmetic_le_lem_5124 [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) : coeff_abs_eq_zero_lem s ≤ s.J := by
  have ht : 1 ≤ coeff_abs_eq_zero_lem s := by linarith [core_arithmetic_le_lem_5716 h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have matrix_linear_ne_zero_lem_686 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : coeff_abs_eq_zero_lem s ≤ s.lam := (le_self_pow₀ ht matrix_linear_ne_zero_lem_686).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.prop_fld_234; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem core_arithmetic_le_lem_1962 (h : 0 ≤ coeff_abs_eq_zero_lem s) : (card_le_lem_296 n a s : ℝ) = 8 * n * coeff_abs_eq_zero_lem s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem core_arithmetic_le_lem_126 (matrix_eq_zero_lem_168 : 6 ≤ s.J) (k : ℕ) : 2 * (s.matrix_linear_le_lem_4 n 10 k : ℝ) * s.J ^ 45 ≤ s.matrix_linear_le_lem_4 n 10 (k + 1) := by
  simp only [Sc.matrix_linear_le_lem_4]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.ArtinGaloisStruct12]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have h_le_hyp_6742 : 6 ≤ s.J ^ 15 := matrix_eq_zero_lem_168.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.ArtinGaloisStruct12 n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left h_le_hyp_6742 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.ArtinGaloisStruct12 n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.ArtinGaloisStruct12 n 10 := by linarith
    _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem matrix_linear_le_lem_2 (matrix_eq_zero_lem_168 : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.matrix_linear_le_lem_4, Nat.sub_zero]
  push_cast
  have hb : (s.ArtinGaloisStruct12 n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.ArtinGaloisStruct12] at *
    nlinarith
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ s.ArtinGaloisStruct12 n 10 := Nat.cast_nonneg _
  have hp : (s.ArtinGaloisStruct12 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ polynomial_rings_eq_lem_496 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem core_arithmetic_le_lem_2204 : IsLogLePred70 := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have core_arithmetic_prop_lem_1342 := core_arithmetic_le_lem_5716 h
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := by linarith
  have matrix_linear_exists_lem_1318 : 0 < coeff_abs_eq_zero_lem s := by linarith
  have matrix_eq_zero_lem_168 := core_arithmetic_le_lem_5124 h
  have h_eq_hyp_4822 := core_arithmetic_le_lem_1962 (n := n) (a := a) (s := s) matrix_linear_exists_lem_1318.le
  have hpa : 1 ≤ coeff_abs_eq_zero_lem s ^ (2 * a) := one_le_pow₀ core_arithmetic_eq_lem_1284
  have polynomial_rings_eq_lem_2624 : coeff_abs_eq_zero_lem s ≤ coeff_abs_eq_zero_lem s ^ 2 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_le_hyp_11142 : 0 ≤ IsConvexMeasureLePred s := by unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred; positivity
  have hinv : (coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ matrix_linear_exists_lem_1318 (by norm_num)]; linarith
  have h_le_hyp_15252 : IsConvexMeasureLePred s ≤ 1 / 4 := by
    unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred
    calc (coeff_abs_eq_zero_lem s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 matrix_linear_exists_lem_1318.le) hinv 2
      _ = 1 / 4 := by norm_num
  have mvpoly_poly_ideal_exists_lem_42 : n * (coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s) = coreArithmeticDef_1504 s a ^ 2 / 4 := by
    rw [coreArithmeticDef_1002, h_eq_hyp_4822]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s := by
    rw [coreArithmeticDef_1002, h_eq_hyp_4822]; simp only [add_sub_cancel_left]; positivity
  have matrix_linear_eq_lem_4016 : coreArithmeticDef_1504 s a ^ 2 ≤ 1 := by
    unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h_det_eq_hyp_6 : coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s ≤ 1 / 4 := by
    have : n * (coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s) ≤ 1 / 4 := by rw [mvpoly_poly_ideal_exists_lem_42]; linarith
    nlinarith
  have core_arithmetic_le_lem_1142 : (n : ℝ) * IsConvexMeasureLePred s ≤ 1 / 2 := by
    unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have h_step_hyp_43844 : coeff_abs_eq_zero_lem s * expDef_4 n a s = ((coeff_abs_eq_zero_lem s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [expDef_4]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => core_arithmetic_le_lem_126 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h_eq_hyp_4822]; nlinarith
  · rw [h_eq_hyp_4822, wittSubspaceDef_534, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ coeff_abs_eq_zero_lem s ^ 2 by linarith)
      (show (0 : ℝ) ≤ coeff_abs_eq_zero_lem s ^ (2 * a) by positivity)]
  · have hl : coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 h.exponent).trans h.ok.2.1
    have he : coeff_abs_eq_zero_lem s ^ 6 = expDef_4 n a s ^ 3 * coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [expDef_4]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [expDef_4]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; positivity)
  · rw [h_step_hyp_43844, Real.sqrt_sq (by positivity), wittSubspaceDef_534, ← pow_mul, ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318.ne', one_pow]
  · rw [← mvpoly_poly_ideal_exists_lem_42]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3346 h_le_hyp_11142 (by linarith) (by linarith)) (by linarith)
  · have h1 := core_arithmetic_le_lem_3084 (η := coreArithmeticDef_1002 n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := matrix_linear_le_lem_2 (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.convex_measure_le_lem_1610 s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have diff_on_diff_exists_lem_8 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * coeff_abs_eq_zero_lem s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM diff_on_diff_exists_lem_8
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ coeff_abs_eq_zero_lem s := by
      have := core_arithmetic_le_lem_5486 h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * coeff_abs_eq_zero_lem s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * coeff_abs_eq_zero_lem s := by ring
      _ ≤ coeff_abs_eq_zero_lem s * coeff_abs_eq_zero_lem s := by gcongr
      _ = coeff_abs_eq_zero_lem s ^ 2 := by ring

end Arithmetic2.E.CoreArithmeticNs4020
