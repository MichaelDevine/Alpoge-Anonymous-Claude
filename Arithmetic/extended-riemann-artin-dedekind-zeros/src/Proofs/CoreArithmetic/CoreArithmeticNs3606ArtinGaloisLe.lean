module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ZmodEq264


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs3606

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem artin_galois_le_lem_3084 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) {M Λ : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_hyp_6862 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    convexMeasureDef_656 sc / 2 * Real.sqrt M + Λ * artinGaloisDef_72 (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ tendstoDef sc 9 := by
  obtain ⟨h_le_hyp_12414, -, -⟩ := hT
  generalize h_step_hyp_60652 : sc.T = T at hM hΛ h_le_hyp_12414 ⊢
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_le_hyp_12414
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_norm_lt_hyp_22
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) h_norm_lt_hyp_22
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hc : convexMeasureDef_656 sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [convexMeasureDef_656, tendstoDef, h_step_hyp_60652]; norm_num
  have h_exp_hyp_112 : tendstoDef sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [tendstoDef, h_step_hyp_60652, Real.rpow_neg val_fld_2864.le]
  rw [h_exp_hyp_112]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have polynomial_rings_eq_lem_496 : 0 < b := hb ▸ Real.rpow_pos_of_pos val_fld_2864 _
  have core_arithmetic_eq_lem_1284 : convexMeasureDef_656 sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have matrix_linear_eq_lem_5150 : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add val_fld_2864, hb, ← Real.rpow_neg val_fld_2864.le]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have h_le_hyp_8702 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have h_step_hyp_58010 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans h_step_hyp_58010) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ val_fld_2864.ne', one_mul]
  have h_le_hyp_12890 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg val_fld_2864.le, ← Real.rpow_mul val_fld_2864.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le]; norm_cast
  have hκ : artinGaloisDef_72 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have core_arithmetic_prop_lem_2620 : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ h_step_hyp_58010 (Real.rpow_nonneg val_fld_2864.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [AnalyticZeroFree.artinGaloisDef_72, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
  have h_step_hyp_23652 : Λ * artinGaloisDef_72 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add val_fld_2864]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add val_fld_2864]; norm_num
    have h_step_hyp_45880 : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have matrix_linear_eq_lem_662 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [matrix_linear_eq_lem_662]; exact Real.rpow_le_rpow (by norm_num) h_norm_lt_hyp_22 (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_hyp_45880 (Real.rpow_nonneg val_fld_2864.le _)
        _ = T := hcc
    have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [AnalyticZeroFree.artinGaloisDef_72]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := polynomial_rings_eq_lem_496.ne'
    have hT' : T ≠ 0 := val_fld_2864.ne'
    calc Λ * artinGaloisDef_72 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_le_hyp_5262 (Real.rpow_nonneg val_fld_2864.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one val_fld_2864).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs3606
