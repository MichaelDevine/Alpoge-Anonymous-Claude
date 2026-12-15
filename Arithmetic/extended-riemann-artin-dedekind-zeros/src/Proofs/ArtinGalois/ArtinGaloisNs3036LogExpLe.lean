module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem log_exp_le_lem_144 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < logDef_56 x a P ∧ logDef_56 x a P ≤ 1 / 50 ∧ 2 ≤ coreArithmeticDef_1306 x a ∧ 1 ≤ logDef_10 x a P ∧ logDef_10 x a P ≤ logDef_32 x a q₀ P ∧
      (coreArithmeticDef_1306 x a : ℝ) * logDef_56 x a P ≤ 1 / 50 ∧ (coreArithmeticDef_1306 x a : ℝ) * logDef_10 x a P * logDef_56 x a P = Real.log P ∧
      ((coreArithmeticDef_1306 x a * logDef_32 x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((coreArithmeticDef_1306 x a * logDef_32 x a q₀ P : ℕ) : ℝ) * logDef_56 x a P) ≤ Z ∧
      h * x ≤ IsCoreArithmeticLePred332 h x q₀ * Real.exp (((logDef_32 x a q₀ P : ℝ) - logDef_10 x a P) * coreArithmeticDef_1306 x a * logDef_56 x a P) ∧
      IsCoreArithmeticLePred332 h x q₀ * Real.exp (((logDef_32 x a q₀ P : ℝ) - 1 - logDef_10 x a P) * coreArithmeticDef_1306 x a * logDef_56 x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh h_step_hyp_29356 h_eq_hyp_1520 hxq IsConvexMeasureExistsPred82 => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have h_le_hyp_160 : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have h_lt_hyp_562 : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := by linarith
  have h_prod_le_hyp_18 : (5 : ℝ) ≤ P := by exact_mod_cast h_step_hyp_29356
  have h_lt_hyp_200 : (0 : ℝ) < P := by linarith
  have h_step_hyp_52740 : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast h_eq_hyp_1520
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  norm_num at polynomial_rings_mem_of_mvpoly_poly_lem_170
  have h_le_hyp_3908 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have h_finrank_hyp_62 : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log h_lt_hyp_200 h_step_hyp_52740
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos polynomial_rings_eq_lem_1442
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have matrix_linear_eq_lem_9940 : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos polynomial_rings_eq_lem_1442 3)
    rw [Real.log_pow] at this
    simpa using this
  have artin_galois_ne_zero_lem_828 : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos polynomial_rings_eq_lem_1442 10)
    rw [Real.log_pow] at this
    simpa using this
  have h_exp_hyp_46 : Real.log P * u ≤ (logDef_10 x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (logDef_10 x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ logDef_10 x a P := by
    unfold logDef_10
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have h_le_hyp_7692 : u ^ 2 ≤ (coreArithmeticDef_1306 x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have h_lt_hyp_812 : (coreArithmeticDef_1306 x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ coreArithmeticDef_1306 x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold coreArithmeticDef_1306
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have h_log_eq_hyp_4 : logDef_56 x a P = Real.log P / ((coreArithmeticDef_1306 x a : ℝ) * logDef_10 x a P) := rfl
  have hbase : IsCoreArithmeticLePred332 h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : logDef_32 x a q₀ P =
      logDef_10 x a P + ⌈3 * (logDef_10 x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [h_log_eq_hyp_4, hbase, hK]
  generalize coreArithmeticDef_1306 x a = N at h_le_hyp_7692 h_lt_hyp_812 hN2 ⊢
  generalize logDef_10 x a P = m at h_exp_hyp_46 hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = artinGaloisDef_1300 at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have log_le_fld_16 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h_le_hyp_10594 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h_le_hyp_4022 : 0 < artinGaloisDef_1300 := by linarith
  obtain ⟨y, h_step_hyp_12596⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / artinGaloisDef_1300 := ⟨_, rfl⟩
  rw [← h_step_hyp_12596]
  have hy0 : 0 ≤ y := by
    rw [h_step_hyp_12596]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) h_le_hyp_4022.le
  have h_mem_hyp_4048 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h_step_hyp_38608 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at h_mem_hyp_4048 h_step_hyp_38608 ⊢
  have hs0 : 0 < artinGaloisDef_1300 / m := div_pos h_le_hyp_4022 hm0
  have core_arithmetic_eq_lem_9086 : y * (artinGaloisDef_1300 / m) = 3 * Q := by
    rw [h_step_hyp_12596, div_mul_div_comm, div_eq_iff (mul_ne_zero h_le_hyp_4022.ne' hm0.ne')]
    ring
  have hs : artinGaloisDef_1300 / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_160 h_le_hyp_4022.le]
  have core_arithmetic_eq_lem_18972 : (N : ℝ) * (artinGaloisDef_1300 / (N * m)) = artinGaloisDef_1300 / m := by
    field_simp
  have h_le_hyp_8952 : 3 * Q ≤ (c : ℝ) * (artinGaloisDef_1300 / m) := by
    rw [← core_arithmetic_eq_lem_9086]
    exact mul_le_mul_of_nonneg_right h_mem_hyp_4048 hs0.le
  have hcs : (c : ℝ) * (artinGaloisDef_1300 / m) ≤ 3 * Q + artinGaloisDef_1300 / m := by
    have h1 := mul_le_mul_of_nonneg_right h_step_hyp_38608.le hs0.le
    rw [add_mul, core_arithmetic_eq_lem_9086, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (artinGaloisDef_1300 / m) < 3 * Q := by
    rw [← core_arithmetic_eq_lem_9086]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have h_le_hyp_396 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← h_lt_hyp_562]; exact IsConvexMeasureExistsPred82
  have h_lt_hyp_2230 : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos h_le_hyp_4022 (mul_pos val_fld_4070 hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos val_fld_4070 hm0)]
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_160 h_le_hyp_4022.le, mul_le_mul_of_nonneg_right log_le_fld_16 hm0.le]
  · rw [core_arithmetic_eq_lem_18972]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have h_lt_hyp_954 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have h_le_hyp_4398 : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have h_eq_hyp_3954 : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq h_le_hyp_160 (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : artinGaloisDef_1300 * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [h_step_hyp_12596, div_le_iff₀ h_le_hyp_4022]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * artinGaloisDef_1300) h2]
    have h_le_hyp_11034 : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul h_le_hyp_4398 hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (artinGaloisDef_1300 / (N * m)) = artinGaloisDef_1300 + c * (artinGaloisDef_1300 / m) := by
      field_simp
    rw [ex]
    calc Real.exp (artinGaloisDef_1300 + c * (artinGaloisDef_1300 / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := artin_galois_ne_zero_lem_828
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) h_le_hyp_396
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (artinGaloisDef_1300 / (N * m)) = c * (artinGaloisDef_1300 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (artinGaloisDef_1300 / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← matrix_linear_eq_lem_9940]; exact Real.exp_le_exp.2 h_le_hyp_8952) h_lt_hyp_2230.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (artinGaloisDef_1300 / (N * m)) = (c - 1) * (artinGaloisDef_1300 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (artinGaloisDef_1300 / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← matrix_linear_eq_lem_9940]; exact Real.exp_lt_exp.2 hc1) h_lt_hyp_2230
      _ = h * x := by field_simp

theorem artin_galois_le_lem_1198 {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ logDef_80 lo P ∧ (P : ℝ) ^ logDef_80 lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_lt_hyp_200 : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have h_exp_hyp_66 : 0 < lo ^ 2 := by positivity
  have core_arithmetic_eq_lem_15176 : Real.log (lo ^ 2) / Real.log P ≤ (logDef_80 lo P : ℝ) := Nat.le_ceil _
  have hv' : (logDef_80 lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have deriv_coeff_nat_deg_le_lem_6 : Real.log ((P : ℝ) ^ logDef_80 lo P) = (logDef_80 lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff h_exp_hyp_66 (by positivity), deriv_coeff_nat_deg_le_lem_6]
    exact (div_le_iff₀ hL).1 core_arithmetic_eq_lem_15176
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), deriv_coeff_nat_deg_le_lem_6, Real.log_mul h_lt_hyp_200.ne' h_exp_hyp_66.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs3036
