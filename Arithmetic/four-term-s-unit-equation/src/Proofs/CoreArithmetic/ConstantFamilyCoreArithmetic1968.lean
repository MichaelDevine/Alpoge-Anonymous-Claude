import Proofs.ConvexMeasure.ConstantFamilyPrimeZmodLe

noncomputable section
namespace Arithmetic2.E.ConstantFamily
namespace CoreArithmeticNs984

def coreArithmeticDef_1968 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def coreArithmeticDef_518 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * coreArithmeticDef_1968 b k + 2 * b)
def coreArithmeticDef_438 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * coreArithmeticDef_1968 b k ^ (b + 2)) ^ (8 * n ^ 2)
def coreArithmeticDef_1150 (b n k : ℕ) : ℕ := 7 * n * coreArithmeticDef_438 b n k * b * coreArithmeticDef_1968 b k ^ 3 * coreArithmeticDef_518 b n k ^ 2

theorem core_arithmetic_eq_lem_20050 (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * coreArithmeticDef_1968 b k ^ 3 * coreArithmeticDef_518 b n k * coreArithmeticDef_1150 b n k ^ (2 * b) + 100 := rfl

theorem core_arithmetic_eq_lem_15572 (b k : ℕ) : (coreArithmeticDef_1968 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold coreArithmeticDef_1968; push_cast; ring

theorem core_arithmetic_eq_lem_1744 (b n k : ℕ) : (coreArithmeticDef_518 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (coreArithmeticDef_1968 b k : ℝ) + 2 * b) := by
  unfold coreArithmeticDef_518; push_cast; ring

theorem core_arithmetic_eq_lem_13968 (b n k : ℕ) : (coreArithmeticDef_438 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (coreArithmeticDef_1968 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold coreArithmeticDef_438; push_cast; ring

theorem core_arithmetic_eq_lem_21984 (b n k : ℕ) : (coreArithmeticDef_1150 b n k : ℝ) =
    7 * n * (coreArithmeticDef_438 b n k : ℝ) * b * (coreArithmeticDef_1968 b k : ℝ) ^ 3 * (coreArithmeticDef_518 b n k : ℝ) ^ 2 := by
  unfold coreArithmeticDef_1150; push_cast; ring

theorem core_arithmetic_eq_lem_19888 (b n k : ℕ) : (comparisonConstant b n k : ℝ) =
    100 * b * n * (coreArithmeticDef_1968 b k : ℝ) ^ 3 * (coreArithmeticDef_518 b n k : ℝ) * (coreArithmeticDef_1150 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [core_arithmetic_eq_lem_20050]; push_cast; ring

theorem core_arithmetic_eq_lem_4796 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem core_arithmetic_le_lem_6448 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem core_arithmetic_le_lem_6150 (hC : IsConvexMeasureLePred14) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (coreArithmeticDef_1968 b k : ℝ) * coreArithmeticDef_2348 b k := by
  have h_step_hyp_29220 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h_le_hyp_14672 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := core_arithmetic_eq_lem_15572 b k
  have h_step_hyp_4904 : 0 < (coreArithmeticDef_1968 b k : ℝ) := by rw [hE]; positivity
  generalize h_mem_hyp_1704 : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have val_fld_5594 : 0 ≤ C := hc0.trans hc1
  have core_arithmetic_exists_lem_758 : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg val_fld_5594 core_arithmetic_exists_lem_758) core_arithmetic_exists_lem_758]
  have h1 : 100 * ((b:ℝ) + 1) ≤ coreArithmeticDef_1968 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (coreArithmeticDef_2894 b * k + 1) ≤ coreArithmeticDef_1968 b k := by
    rw [hE]
    calc (k:ℝ) * (coreArithmeticDef_2894 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (coreArithmeticDef_2894 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 core_arithmetic_exists_lem_758])
  have heq : coreArithmeticDef_2348 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (coreArithmeticDef_2894 b * k + 1))) := rfl
  have artin_galois_exists_of_submodule_matrix_lem : 1 / (coreArithmeticDef_1968 b k : ℝ) ≤ coreArithmeticDef_2348 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ h_step_hyp_4904]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ h_step_hyp_4904] at artin_galois_exists_of_submodule_matrix_lem; linarith

theorem exp_le_lem_100 {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (h_le_hyp_11748 : 1 ≤ E * e) :
    20 ≤ logSqrtDef_6 b n e ∧ logSqrtDef_6 b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (logSqrtDef_6 b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have h_step_hyp_29220 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h_le_hyp_4998 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have h_eq_hyp_2712 : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have diff_on_diff_exists_lem_8 : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (1 / e) := Real.log_nonneg h_eq_hyp_2712
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have h_log_le_hyp_564 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : logSqrtDef_6 b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have h_exp_hyp_44 : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize h_step_hyp_54720 : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA h_exp_hyp_44
  have h_le_hyp_4022 : 0 ≤ L := by
    rw [← h_step_hyp_54720]; exact add_nonneg (mul_nonneg (by positivity) h_log_le_hyp_998) (mul_nonneg (by positivity) h_log_le_hyp_564)
  have h_le_hyp_10150 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left h_log_le_hyp_354 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← h_step_hyp_54720]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have h_dvd_hyp_100 : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have matrix_linear_eq_zero_lem_508 : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt h_le_hyp_4022]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : logSqrtDef_6 b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_508 (by positivity)
    calc Real.exp (logSqrtDef_6 b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h_exp_hyp_44 _

theorem core_arithmetic_le_of_exp_lem_10 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (h_le_hyp_11748 : 1 ≤ E * e)
    (h_le_hyp_4768 : 20 ≤ logSqrtDef_6 b n e) (h_le_hyp_4324 : logSqrtDef_6 b n e ≤ Ab) (h_mem_hyp_2262 : 1 ≤ H * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * coreArithmeticDef_748 b n e := by
  have h_step_hyp_29220 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [coreArithmeticDef_748, expDef_34, coreArithmeticDef_1184]
  generalize h_step_hyp_52054 : logSqrtDef_6 b n e = A at h_le_hyp_4768 h_le_hyp_4324 h_mem_hyp_2262 ⊢
  generalize h_exp_hyp_98 : Real.exp (-A ^ 2 / 2) = Z at h_mem_hyp_2262 ⊢
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have polynomial_rings_eq_lem_496 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have core_arithmetic_le_lem_1142 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ h_mem_hyp_2262) (one_le_pow₀ h_le_hyp_11748)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ h_ne_zero_hyp_1368]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := core_arithmetic_le_lem_6448 _ _ _ _ b

theorem core_arithmetic_le_of_exp_lem_4 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (h_le_hyp_11748 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (h_le_hyp_4768 : 20 ≤ logSqrtDef_6 b n e) (h_le_hyp_4324 : logSqrtDef_6 b n e ≤ Ab) (h_mem_hyp_2262 : 1 ≤ H * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (expDef_34 b n e * (e * coreArithmeticDef_1184 b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have h_step_hyp_29220 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [expDef_34, coreArithmeticDef_1184]
  generalize h_step_hyp_52054 : logSqrtDef_6 b n e = A at h_le_hyp_4768 h_le_hyp_4324 h_mem_hyp_2262 ⊢
  generalize h_exp_hyp_98 : Real.exp (-A ^ 2 / 2) = Z at h_mem_hyp_2262 ⊢
  have h_diff_hyp : 0 < Z := by rw [← h_exp_hyp_98]; exact Real.exp_pos _
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  have h_le_hyp_14080 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have polynomial_rings_eq_lem_496 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have core_arithmetic_le_lem_1142 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    core_arithmetic_eq_lem_4796 _ _ _ _ _ b
  have core_arithmetic_eq_of_matrix_lem_356 : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, core_arithmetic_eq_of_matrix_lem_356]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_11748) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ h_mem_hyp_2262) (one_le_pow₀ h_le_hyp_11748)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ h_ne_zero_hyp_1368]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ h_step_hyp_29220)) (one_le_pow₀ hE)) (one_le_pow₀ h_le_hyp_14080)
  rw [div_le_iff₀ hD]
  have core_arithmetic_prop_lem_3428 : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 core_arithmetic_prop_lem_3428
  linarith

end CoreArithmeticNs984

set_option maxHeartbeats 1000000 in
open CoreArithmeticNs984 in
theorem core_arithmetic_le_lem_494 : IsConvexMeasureEqPred196 := by
  intro hC b n k hb hn hk
  have h_step_hyp_29220 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have h_le_hyp_11748 := core_arithmetic_le_lem_6150 hC hb hk
  generalize h_le_hyp_1616 : (coreArithmeticDef_1968 b k : ℝ) = E at h_le_hyp_11748
  have h_step_hyp_4904 : (0:ℝ) ≤ E := by rw [← h_le_hyp_1616]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg h_step_hyp_4904 (sub_nonneg.2 he1)]
  obtain ⟨h_le_hyp_4768, h_le_hyp_4324, h_mvpoly_poly_ne_zero_hyp_8⟩ := exp_le_lem_100 hb hn he0 he1 h_le_hyp_11748
  have h_eq_hyp_5358 := core_arithmetic_eq_lem_1744 b n k
  have h_ne_zero_hyp_124 := core_arithmetic_eq_lem_13968 b n k
  have h_exists_hyp_348 := core_arithmetic_eq_lem_21984 b n k
  have hF := core_arithmetic_eq_lem_19888 b n k
  rw [h_le_hyp_1616] at h_eq_hyp_5358 h_ne_zero_hyp_124 h_exists_hyp_348 hF
  rw [← h_eq_hyp_5358] at h_le_hyp_4324
  rw [← h_ne_zero_hyp_124] at h_mvpoly_poly_ne_zero_hyp_8
  generalize (coreArithmeticDef_518 b n k : ℝ) = Ab at h_le_hyp_4324 h_eq_hyp_5358 h_exists_hyp_348 hF
  generalize (coreArithmeticDef_438 b n k : ℝ) = H at h_mvpoly_poly_ne_zero_hyp_8 h_ne_zero_hyp_124 h_exists_hyp_348
  generalize (coreArithmeticDef_1150 b n k : ℝ) = Y at h_exists_hyp_348 hF
  generalize (comparisonConstant b n k : ℝ) = F at hF ⊢
  generalize he : coreArithmeticDef_2348 b k = e at *
  have h_ne_zero_hyp_1368 : 0 < logSqrtDef_6 b n e := by linarith
  have h_le_hyp_14080 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (logSqrtDef_6 b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans h_mvpoly_poly_ne_zero_hyp_8
  have h_mem_hyp_2262 : 1 ≤ H * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2) := by
    have h0 : Real.exp (logSqrtDef_6 b n e ^ 2 / 2) * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show logSqrtDef_6 b n e ^ 2 / 2 + -(logSqrtDef_6 b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right h_mvpoly_poly_ne_zero_hyp_8 (Real.exp_pos _).le
  have core_arithmetic_eq_lem_15176 := core_arithmetic_le_of_exp_lem_10 hb hn he0 h_le_hyp_11748 h_le_hyp_4768 h_le_hyp_4324 h_mem_hyp_2262
  have hx := core_arithmetic_le_of_exp_lem_4 hb hn he0 h_le_hyp_11748 hE hH h_le_hyp_4768 h_le_hyp_4324 h_mem_hyp_2262
  rw [← h_exists_hyp_348] at core_arithmetic_eq_lem_15176 hx
  have hY : 1 ≤ Y := by
    rw [h_exists_hyp_348]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) h_step_hyp_29220)
      (one_le_pow₀ hE)) (one_le_pow₀ h_le_hyp_14080)
  have h_le_hyp_1480 : 1 ≤ Y ^ b := one_le_pow₀ hY
  have h_le_hyp_4382 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have core_arithmetic_prop_lem_3428 : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le h_step_hyp_29220 hnR
  have val_fld_1674 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have val_fld_2138 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have prop_fld_1538 : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le core_arithmetic_prop_lem_3428 val_fld_2138) h_le_hyp_4382)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le core_arithmetic_prop_lem_3428 val_fld_1674) h_le_hyp_4382)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le core_arithmetic_prop_lem_3428 val_fld_2138) h_le_hyp_14080) h_le_hyp_1480)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le core_arithmetic_prop_lem_3428 h_le_hyp_4382)
  have h_le_hyp_9894 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE h_le_hyp_14080)
  have h_le_hyp_2398 : 1 ≤ Ab / logSqrtDef_6 b n e := by rw [le_div_iff₀ h_ne_zero_hyp_1368]; linarith
  have h_le_hyp_8874 : e / logSqrtDef_6 b n e ≤ 1 := by rw [div_le_iff₀ h_ne_zero_hyp_1368]; linarith
  have h_lt_hyp_468 : 0 ≤ e / logSqrtDef_6 b n e := by positivity
  have h_step_hyp_6400 : e * (e / logSqrtDef_6 b n e) ≤ 1 := (mul_le_of_le_one_left h_lt_hyp_468 he1).trans h_le_hyp_8874
  have h_le_hyp_474 : 0 ≤ e * (e / logSqrtDef_6 b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / logSqrtDef_6 b n e) * (E * e) := one_le_mul_of_one_le_of_one_le h_le_hyp_2398 h_le_hyp_11748
      _ = Ab * E * (e / logSqrtDef_6 b n e) := by ring
      _ ≤ F * (e / logSqrtDef_6 b n e) := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_468
  · have abs_sum_le_lem_246 : 0 ≤ coreArithmeticDef_748 b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * coreArithmeticDef_748 b n e :=   core_arithmetic_eq_lem_15176
      _ = (2 * Y ^ b) * (coreArithmeticDef_748 b n e /    2) := by ring
      _ ≤ F * (coreArithmeticDef_748 b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : coreArithmeticDef_2326 b n e = max 3 (8 / (e * (e * (e / logSqrtDef_6 b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h_dvd_hyp_98 := one_le_mul_of_one_le_of_one_le h_le_hyp_2398 (one_le_pow₀ (n := 3) h_le_hyp_11748)
      calc (8:ℝ) ≤ 8 * ((Ab / logSqrtDef_6 b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / logSqrtDef_6 b n e))) := by ring
        _ ≤ F * (e * (e * (e / logSqrtDef_6 b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : absDef_126 b n e = max 2 (|sqrtDef_12 b n e + e * (e / logSqrtDef_6 b n e)| + 2) := rfl
      have hr : sqrtDef_12 b n e = max (5 * coreArithmeticDef_1184 b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expDef_34 b n e * (e * coreArithmeticDef_1184 b n e) ^ b)))) := rfl
      have h_le_hyp_12212 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expDef_34 b n e * (e * coreArithmeticDef_1184 b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [h_le_hyp_12212]))
          _ = _ := Real.sqrt_sq (by linarith)
      have h_eq_hyp_2426 : coreArithmeticDef_1184 b n e ≤ 1 := by unfold coreArithmeticDef_1184; exact h_le_hyp_8874
      have h_lt_hyp_894 : 0 ≤ sqrtDef_12 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : sqrtDef_12 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg h_lt_hyp_894 h_le_hyp_474)]
      linarith

end Arithmetic2.E.ConstantFamily
