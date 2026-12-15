module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs832

theorem log_le_lem_48 {S CoreArithmeticNs3504 T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (h_le_hyp_4022 : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) * Real.log (2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      CoreArithmeticNs3504 * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_mem_hyp_4330 : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have h_le_hyp_10120 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * CoreArithmeticNs3504 * S ^ k + 2) ≤ 8 * CoreArithmeticNs3504 * S ^ (k + 7) := by
    have h1 : 2 * CoreArithmeticNs3504 * S ^ k + 2 ≤ 4 * CoreArithmeticNs3504 * S ^ k := by nlinarith
    calc L * (2 * CoreArithmeticNs3504 * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * CoreArithmeticNs3504 * S ^ k) := by gcongr
      _ = 8 * CoreArithmeticNs3504 * S ^ (k + 7) := by ring
  have h_ne_zero_hyp_1368 : 1 ≤ L * (2 * CoreArithmeticNs3504 * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * CoreArithmeticNs3504 * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CoreArithmeticNs3504) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_4022 h2
  have hx : 2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * CoreArithmeticNs3504 * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * CoreArithmeticNs3504 * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * CoreArithmeticNs3504 * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have diff_on_diff_exists_lem_8 : Real.log (2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * CoreArithmeticNs3504 * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have h_log_eq_hyp_6 : Real.log (16 * CoreArithmeticNs3504 * S ^ (k + 17)) = Real.log 16 + Real.log CoreArithmeticNs3504 + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have h_log_le_hyp_524 : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have h_log_ne_zero_hyp : Real.log CoreArithmeticNs3504 ≤ S := (Real.log_le_log (by linarith) h_step_hyp_44056).trans (hT.trans hz)
  have h_mem_hyp_2646 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_le_hyp_862 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_log_hyp_534 : Real.log (2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left h_mem_hyp_2646 (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have val_fld_3972 : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) * Real.log (2 * (L * (2 * CoreArithmeticNs3504 * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * CoreArithmeticNs3504 * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact h_log_hyp_534.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (CoreArithmeticNs3504 * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (CoreArithmeticNs3504 * S ^ (2 * k + 27)) := by gcongr
    _ = CoreArithmeticNs3504 * S ^ (2 * k + 30) := by ring

theorem core_arithmetic_le_lem_6784 {S M CoreArithmeticNs3504 β : ℝ} (h_step_hyp_27600 h_step_hyp_45968 : ℕ) (h_le_hyp_1344 : 100 ≤ S) (val_fld_4070 : 0 ≤ CoreArithmeticNs3504) (hNM : CoreArithmeticNs3504 ≤ M)
    (h_le_hyp_2972 : 1 ≤ β) :
    2 * M * β * S ^ h_step_hyp_27600 + 2 * CoreArithmeticNs3504 * β * S ^ h_step_hyp_45968 + CoreArithmeticNs3504 * S ^ (2 * h_step_hyp_45968 + 30) ≤
      2 * M * β * S ^ (h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m, m + 1 ≤ h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33 → S ^ m * 100 ≤ S ^ (h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left h_le_hyp_1344 (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33) := pow_le_pow_right₀ hS1 hm
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have prop_fld_1538 : 0 ≤ M := val_fld_4070.trans hNM
  have h_step_hyp_47798 : 0 ≤ M * β := mul_nonneg prop_fld_1538 h_ne_zero_hyp_1696.le
  have h_not_hyp_44 : 0 ≤ CoreArithmeticNs3504 * β := mul_nonneg val_fld_4070 h_ne_zero_hyp_1696.le
  have hP0 : 0 ≤ S ^ (h_step_hyp_27600 + 2 * h_step_hyp_45968 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 h_step_hyp_27600 (by omega)) h_step_hyp_47798
  have p2 := mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 h_step_hyp_45968 (by omega)) h_not_hyp_44
  have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 (2 * h_step_hyp_45968 + 30) (by omega)) val_fld_4070
  have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_right hNM (mul_nonneg h_ne_zero_hyp_1696.le hP0)
  have h_le_hyp_12998 : CoreArithmeticNs3504 ≤ M * β := hNM.trans (le_mul_of_one_le_right prop_fld_1538 h_le_hyp_2972)
  have core_arithmetic_iff_lem_736 := mul_le_mul_of_nonneg_right h_le_hyp_12998 hP0
  have matrix_linear_eq_lem_10522 := mul_nonneg h_step_hyp_47798 hP0
  linarith

theorem core_arithmetic_le_lem_4326 {Λ M β S : ℝ} (h_le_hyp_1344 : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have log_height_le_lem_26 : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_le_hyp_1344 (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [log_height_le_lem_26 4 le_rfl, log_height_le_lem_26 5 (by norm_num), log_height_le_lem_26 8 (by norm_num)]

end ArtinDedekindLSeries.CoreArithmeticNs832

end
