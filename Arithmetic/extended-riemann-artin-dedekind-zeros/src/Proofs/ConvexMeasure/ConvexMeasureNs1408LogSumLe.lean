module

public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs1408

open AnalyticZeroFree PlacedTensorLiouville

theorem log_sum_le_lem_144 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {κ m : ℕ} {B N : ℝ} (hN : 0 < N) (hB₀ : 0 ≤ B)
    (hBN : B * sc.T ^ 4 ≤ N) (hκ : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∑ _i ∈ Finset.range m, 2 * artinGaloisDef_72 (κ * (m + 1) * B / N) (κ * (m + 1) * Real.log 3) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_eq_hyp_8478 : (36 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (36 : ℝ) ≤ 10 ^ 2)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 5000)) hT.1)
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_sum_hyp_8]
  rcases Nat.eq_zero_or_pos κ with h_le_hyp_5262 | h_le_hyp_5262
  · subst h_le_hyp_5262
    have core_arithmetic_exists_lem_758 : artinGaloisDef_72 0 0 = 0 := by
      unfold artinGaloisDef_72
      rw [Real.zero_rpow (by norm_num)]
      simp
    simp only [Nat.cast_zero, zero_mul, zero_div, core_arithmetic_exists_lem_758, mul_zero]
    exact (Real.rpow_pos_of_pos val_fld_2864 _).le
  have hu1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_5262
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr h_le_hyp_2576) (by linarith : (0 : ℝ) ≤ m + 1)]
  have hS : (κ : ℝ) * (m + 1) ≤ sc.T := hκ.trans hu1
  have hS0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
  have h_le_hyp_5610 : B / N ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hN]
    have val_fld_1524 : 0 < sc.T ^ 4 := by positivity
    calc B = B * sc.T ^ 4 * (sc.T ^ 4)⁻¹ := by field_simp
      _ ≤ N * (sc.T ^ 4)⁻¹ := by gcongr
      _ = (sc.T ^ 4)⁻¹ * N := mul_comm _ _
  have h_le_hyp_8702 : 0 ≤ (κ : ℝ) * (m + 1) * B / N := by positivity
  have hτ : (κ : ℝ) * (m + 1) * B / N ≤ sc.T ^ (-3 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N = ((κ : ℝ) * (m + 1)) * (B / N) := by ring
      _ ≤ sc.T * (sc.T ^ 4)⁻¹ := mul_le_mul hS h_le_hyp_5610 (div_nonneg hB₀ hN.le) val_fld_2864.le
      _ = sc.T ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
        field_simp
  have h_le_hyp_12890 : ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-2 : ℝ) := by
    calc ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = sc.T ^ ((-3 : ℝ) * (3 / 4)) := (Real.rpow_mul val_fld_2864.le _ _).symm
      _ ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_log_le_hyp_540 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_log_le_hyp_1026 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hh : (κ : ℝ) * (m + 1) * Real.log 3 ≤ 2 * sc.T := by
    calc (κ : ℝ) * (m + 1) * Real.log 3 ≤ sc.T * 2 := mul_le_mul hS h_log_le_hyp_540 h_log_le_hyp_1026 val_fld_2864.le
      _ = 2 * sc.T := mul_comm _ _
  have infPlaceFinPlaceDiscrDef : 0 ≤ (κ : ℝ) * (m + 1) * Real.log 3 := mul_nonneg hS0 h_log_le_hyp_1026
  have h_cont_hyp_180 : (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 2 * sc.T ^ (-2 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ sc.T ^ (-3 : ℝ) * (2 * sc.T) :=
          mul_le_mul hτ hh infPlaceFinPlaceDiscrDef (Real.rpow_nonneg val_fld_2864.le _)
      _ = 2 * (sc.T ^ (-3 : ℝ) * sc.T) := by ring
      _ = 2 * sc.T ^ (-2 : ℝ) := by
        rw [← Real.rpow_add_one val_fld_2864.ne']
        norm_num
  have hk : artinGaloisDef_72 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 3 * sc.T ^ (-1 : ℝ) := by
    unfold artinGaloisDef_72
    have hsq : (3 * sc.T ^ (-1 : ℝ)) ^ 2 = 9 * sc.T ^ (-2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-1 : ℝ)) 2, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have h2 := Real.rpow_nonneg val_fld_2864.le (-2 : ℝ)
    calc Real.sqrt (3 * ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) +
          (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3))
        ≤ Real.sqrt ((3 * sc.T ^ (-1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 3 * sc.T ^ (-1 : ℝ) := Real.sqrt_sq (by positivity)
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) := Real.sqrt_nonneg _
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have core_arithmetic_eq_lem_18972 : (6 : ℝ) = (36 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [core_arithmetic_eq_lem_18972]
    exact Real.rpow_le_rpow (by norm_num) h_eq_hyp_8478 (by norm_num)
  calc (m : ℝ) * (2 * artinGaloisDef_72 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3))
      ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (3 * sc.T ^ (-1 : ℝ))) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
    _ = 6 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by ring
    _ ≤ sc.T ^ ((1 : ℝ) / 2) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
    _ = sc.T ^ ((1 : ℝ) / 2 + 1 / 1000 + (-1)) := by rw [Real.rpow_add val_fld_2864, Real.rpow_add val_fld_2864]; ring
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs1408

end
