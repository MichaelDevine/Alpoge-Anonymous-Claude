module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs602

theorem sqrt_le_lem_138 {Θ T : ℝ} {K N₃ N₄ : ℕ} (hΘ : 10 ^ 4 ≤ Θ) (hT : 100 ≤ T) (hK : 10 ^ 8 ≤ K)
    (h_eq_hyp_7612 : Θ ^ K ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN₃ : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300)
    (h_le_hyp_8866 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700) :
    (N₄ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
    Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 5 : ℝ)) ∧
    (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) *
        (Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) ≤
      T ^ (-(3 / 5 : ℝ)) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_hyp_13736 : (6 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hK' : (100000000 : ℕ) ≤ K := le_trans (by norm_num) hK
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, Θ ^ (K * n) ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ n := fun n => by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h_le_hyp_6660 _) h_eq_hyp_7612 n
  have h_le_hyp_14224 : T ^ (1 / 2000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (50 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    congr 1
    norm_num
  have h_le_hyp_11598 : T ^ (1 / 20 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (5000 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    congr 1
    norm_num
  have hX : Θ ^ 1260301 ≤ T ^ (1 / 20 : ℝ) := by
    rw [h_le_hyp_11598]
    exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) (deriv_coeff_nat_deg_le_lem_6 5000)
  have ha0 : (0 : ℝ) ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have hba : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(13 / 20 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hca : T ^ (-(3 / 5 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]
    congr 1
    norm_num
  have h_lt_hyp_26 : (1 : ℝ) ≤ Θ ^ 300 := one_le_pow₀ h_le_hyp_10286
  have hmid : Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤
      2 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hba (pow_nonneg h_le_hyp_6660 300)]
  refine ⟨?_, ?_, ?_⟩
  · calc (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := h_le_hyp_8866
      _ ≤ Θ * Θ ^ 1470000 := by nlinarith [pow_nonneg h_le_hyp_6660 1470000]
      _ = Θ ^ 1470001 := by ring
      _ ≤ Θ ^ (K * 50) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
      _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ (50 : ℕ) := deriv_coeff_nat_deg_le_lem_6 50
      _ = T ^ (1 / 2000 : ℝ) := h_le_hyp_14224.symm
  · have h2 : 2 * Θ ^ 300 ≤ T ^ (1 / 20 : ℝ) := by
      refine le_trans ?_ (le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num : 301 ≤ 1260301)) hX)
      nlinarith [pow_nonneg h_le_hyp_6660 300]
    calc Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤
          2 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := hmid
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := mul_le_mul_of_nonneg_right h2 ha0
      _ = T ^ (-(3 / 5 : ℝ)) := hca.symm
  · have hN : (N₃ : ℝ) * N₄ ≤ (2 * Θ ^ 1050000) ^ 2 := by
      calc (N₃ : ℝ) * N₄ ≤ (2 * (Θ ^ 2100) ^ 300) * (2 * (Θ ^ 2100) ^ 700) :=
            mul_le_mul hN₃ h_le_hyp_8866 (Nat.cast_nonneg _) (by positivity)
        _ = (2 * Θ ^ 1050000) ^ 2 := by ring
    have hs : Real.sqrt (N₃ * N₄) ≤ 2 * Θ ^ 1050000 := by
      calc Real.sqrt (N₃ * N₄) ≤ Real.sqrt ((2 * Θ ^ 1050000) ^ 2) := Real.sqrt_le_sqrt hN
        _ = 2 * Θ ^ 1050000 := Real.sqrt_sq (by positivity)
    have h_step_hyp_7254 : Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤
        3 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right h_lt_hyp_26 ha0]
    have hfst : (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) ≤ 2 * Θ ^ 1260000 := by
      calc (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) ≤ (Θ ^ 2100) ^ 100 * (2 * Θ ^ 1050000) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * Θ ^ 1260000 := by ring
    have core_arithmetic_eq_lem_23628 : 6 * Θ ^ 1260300 ≤ T ^ (1 / 20 : ℝ) := by
      refine le_trans ?_ hX
      nlinarith [pow_nonneg h_le_hyp_6660 1260300]
    calc (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) *
          (Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) ≤
          (2 * Θ ^ 1260000) * (3 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ))) :=
          mul_le_mul hfst h_step_hyp_7254 (by positivity) (by positivity)
      _ = 6 * Θ ^ 1260300 * T ^ (-(13 / 20 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 ha0
      _ = T ^ (-(3 / 5 : ℝ)) := hca.symm

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs602
