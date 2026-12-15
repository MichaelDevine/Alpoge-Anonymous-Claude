module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326

theorem core_arithmetic_le_of_log_lem_20 {T β Y d artinGaloisDef_1328 : ℝ} {n R a cH aH mvpoly_poly_det_exists_lem_2 CoreArithmeticNs966 c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hd : d ≤ T) (h_ne_hyp_148 : 1 ≤ artinGaloisDef_1328) (prop_fld_2202 : artinGaloisDef_1328 ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (h_le_hyp_8826 : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (h_le_hyp_15186 : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * CoreArithmeticNs966 + 5) (h_mem_hyp_4096 : aH = a * cH) (h_diff_on_diff_hyp_6 : mvpoly_poly_det_exists_lem_2 = aH + a + 200) (h_compact_hyp_6 : 2 ≤ CoreArithmeticNs966)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * CoreArithmeticNs966))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * CoreArithmeticNs966))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * CoreArithmeticNs966))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * artinGaloisDef_1328 * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ mvpoly_poly_det_exists_lem_2 ∧
    (50 * artinGaloisDef_1328 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ mvpoly_poly_det_exists_lem_2 ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * CoreArithmeticNs966))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * CoreArithmeticNs966))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_prime_mem_hyp_6 : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos val_fld_2864 k
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
  have val_fld_6406 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) val_fld_2864.le]
  have ha0 : a ≠ 0 := by omega
  have h_step_hyp_35408 : T ^ a = T ^ (20 * CoreArithmeticNs966) * T ^ 5 := by rw [ha, pow_add]
  have val_fld_2826 : (100 : ℝ) ≤ T ^ (20 * CoreArithmeticNs966) := hT.trans (le_self_pow₀ val_fld_5822 (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd core_arithmetic_exists_lem_828 (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) core_arithmetic_exists_lem_828
  have h_step_hyp_29356 : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT val_fld_6406 (by norm_num) val_fld_2864.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (h_prime_mem_hyp_6 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd core_arithmetic_exists_lem_828 (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * CoreArithmeticNs966))⁻¹ := by
    rw [h_step_hyp_35408, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * CoreArithmeticNs966))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * CoreArithmeticNs966))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * CoreArithmeticNs966))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (h_prime_mem_hyp_6 5)).2 h_step_hyp_29356) (inv_nonneg.2 (h_prime_mem_hyp_6 _).le)
      _ = (T ^ (20 * CoreArithmeticNs966))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (h_prime_mem_hyp_6 a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * CoreArithmeticNs966))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * CoreArithmeticNs966))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * CoreArithmeticNs966))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) val_fld_2826
    linarith [h4, hX, hE]
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_mem_hyp_3552 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_le_hyp_4640 : 0 < β * T := by linarith
  have h_step_hyp_14712 : T ≤ β * T := le_mul_of_one_le_left val_fld_2864.le hβ
  have h_le_hyp_214 : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (h_prime_mem_hyp_6 a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg h_ne_zero_hyp_1696.le (h_prime_mem_hyp_6 a).le) h_le_hyp_214 _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, h_mem_hyp_4096]; congr 1
  have h_ne_zero_hyp_1506 : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos h_ne_zero_hyp_1696 (h_prime_mem_hyp_6 a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ val_fld_2864.le h_step_hyp_14712 a) (h_prime_mem_hyp_6 a).le (pow_pos h_le_hyp_4640 _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
        _ ≤ Y := h_le_hyp_8826
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos h_ne_zero_hyp_1506 (h_prime_mem_hyp_6 a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := h_le_hyp_15186
      _ ≤ T ^ 20 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ mvpoly_poly_det_exists_lem_2 := by
    intro Q h_ne_zero_hyp_604 hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ val_fld_2864.le h_step_hyp_14712 200)) hG h_ne_zero_hyp_1506.le (pow_pos h_le_hyp_4640 _).le
      _ = (β * T) ^ mvpoly_poly_det_exists_lem_2 := by rw [← pow_add, h_diff_on_diff_hyp_6]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * artinGaloisDef_1328 * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * artinGaloisDef_1328 * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left prop_fld_2202 (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (h_prime_mem_hyp_6 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (h_prime_mem_hyp_6 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * artinGaloisDef_1328 * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (h_prime_mem_hyp_6 20).le
  have core_arithmetic_eq_lem_23628 : 50 * artinGaloisDef_1328 * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ mvpoly_poly_det_exists_lem_2 :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
  have h7 : (50 * artinGaloisDef_1328 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ mvpoly_poly_det_exists_lem_2 := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * artinGaloisDef_1328 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_dvd_hyp_98 : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have h_step_hyp_33862 : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd core_arithmetic_exists_lem_828 (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_hyp_33862 (by norm_num)) (h_prime_mem_hyp_6 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (h_prime_mem_hyp_6 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ val_fld_5822 (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (h_prime_mem_hyp_6 a)).2 hnum
  have h_eq_hyp_32 : 100 * d ^ 2 * (T ^ (20 * CoreArithmeticNs966))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (h_prime_mem_hyp_6 10).le
    have has_deriv_eq_lem_62 : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
    have h_step_hyp_21676 : T ^ 15 ≤ T ^ (20 * CoreArithmeticNs966) := pow_le_pow_right₀ val_fld_5822 (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * CoreArithmeticNs966))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * CoreArithmeticNs966) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (h_prime_mem_hyp_6 _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right has_deriv_eq_lem_62 (h_prime_mem_hyp_6 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (h_prime_mem_hyp_6 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * CoreArithmeticNs966) := by rw [one_mul]; exact h_step_hyp_21676
  have h_step_hyp_48100 : (T ^ (20 * CoreArithmeticNs966))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (h_prime_mem_hyp_6 _) (pow_le_pow_right₀ val_fld_5822 (by omega))
  exact ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
