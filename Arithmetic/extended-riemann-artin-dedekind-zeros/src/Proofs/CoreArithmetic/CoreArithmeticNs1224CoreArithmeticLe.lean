module
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs1224

open AnalyticZeroFree

theorem core_arithmetic_le_of_log_lem_16 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {c : ℕ} (hc : 2000 ≤ c) {Θ : ℝ} (hΘ : 1 ≤ Θ)
    {r m : ℕ} (h_le_hyp_10594 : m ≤ r) {q q' N₁ : ℕ} [NeZero q] [NeZero q'] [NeZero N₁]
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') (hq : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (h_log_hyp_70 : Real.log q ^ c ≤ sc.T) :
    (q' : ℝ) ≤ q ∧ 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q ∧
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      1 ≤ Real.log q ∧ ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ sc.T := by
  have h_le_hyp_264 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  generalize sc.T = T at h_le_hyp_264 hq h_log_hyp_70 ⊢
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ T :=
    ((pow_one (10 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans h_le_hyp_264
  have h2 : (2 : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by
    have h_step_hyp_13280 : (2 : ℝ) ^ 2000 ≤ T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 2000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 2000 ≤ 5000))).trans h_le_hyp_264
    calc (2 : ℝ) = ((2 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h_step_hyp_13280 (by positivity)
      _ = T ^ (1 / 2000 : ℝ) := by norm_num
  clear h_le_hyp_264
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_ne_zero_hyp_2010
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hN1 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have h_step_hyp_28382 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have h_prime_mem_hyp_6 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
  have hfac : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_hyp_28382 hr1) h_prime_mem_hyp_6
  have h_step_hyp_25678 : (q' : ℝ) ≤ q := by
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * T ^ 10) := mul_le_mul_of_nonneg_left hfac (by linarith)
      _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
      _ ≤ q := hq
  have h_step_hyp_6192 : T ^ 10 ≤ (q : ℝ) := by
    calc T ^ 10 = 1 * T ^ 10 := (one_mul _).symm
      _ ≤ (q' * 3 ^ r * ((r : ℝ) + 1)) * T ^ 10 :=
          mul_le_mul_of_nonneg_right
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_hyp_10924 h_step_hyp_28382) hr1)
            (by linarith)
      _ ≤ q := hq
  have h_le_hyp_9424 : T ≤ (q : ℝ) := (le_self_pow₀ val_fld_5822 (by norm_num)).trans h_step_hyp_6192
  have h_log_hyp_282 : 1 ≤ Real.log q := by
    have he : Real.exp 1 ≤ (q : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) he
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ T := fun c' hc' =>
    (pow_le_pow_right₀ h_log_hyp_282 hc').trans h_log_hyp_70
  have hc0 : c ≠ 0 := by omega
  have hlq : Real.log q ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log q ≤ T ^ ((c : ℝ)⁻¹) := by
      calc Real.log q = (Real.log q ^ c) ^ ((c : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ T ^ ((c : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (by linarith) _) h_log_hyp_70 (by positivity)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 ?_)
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2000)
    exact_mod_cast hc
  have hsplit : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  have h_step_hyp_14350 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_step_hyp_25678
  have hsum : Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) := by
    rw [hsplit]
    nlinarith
  have h_le_hyp_6428 : (N₁ : ℝ) ≤ q' := by
    have h_eq_hyp_7168 : (1 : ℝ) ≤ Θ ^ ((c : ℝ) * Θ) :=
      Real.one_le_rpow hΘ (mul_nonneg (Nat.cast_nonneg c) (by linarith))
    calc (N₁ : ℝ) = N₁ * 1 := (mul_one _).symm
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left h_eq_hyp_7168 (by linarith)
      _ ≤ q' := hq'
  have h_log_le_hyp_502 : 0 ≤ Real.log q' := Real.log_nonneg h_le_hyp_10924
  have h_log_ne_zero_hyp : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (h_le_hyp_6428.trans h_step_hyp_25678)
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_le_hyp_10594
  have hm : (m : ℝ) + 1 ≤ r + 1 := by
    have : (m : ℝ) ≤ r := by exact_mod_cast h_le_hyp_10594
    linarith
  refine ⟨h_step_hyp_25678, ?_, hsum, by linarith, h_log_hyp_282, deriv_coeff_nat_deg_le_lem_6⟩
  calc 3 ^ m * ((m : ℝ) + 1) * q' * T ^ 10 = (3 ^ m * ((m : ℝ) + 1)) * (q' * T ^ 10) := by ring
    _ ≤ (3 ^ r * ((r : ℝ) + 1)) * (q' * T ^ 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h3 hm (by positivity) (by positivity))
          (mul_nonneg (by linarith) (by linarith))
    _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
    _ ≤ q := hq

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs1224

end
