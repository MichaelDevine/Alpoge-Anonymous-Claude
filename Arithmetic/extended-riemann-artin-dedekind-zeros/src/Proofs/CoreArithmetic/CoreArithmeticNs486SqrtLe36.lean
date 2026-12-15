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

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs486

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem sqrt_le_lem_36 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) {M Λ : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_hyp_6862 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + tendstoDef sc 3 + 2 * (tendstoDef sc 2 * Real.sqrt M) ≤ tendstoDef sc 9 := by
  obtain ⟨h_le_hyp_12414, -, -⟩ := hT
  have e2 : tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [ArtinDedekindLSeries.ConvexMeasureNs1482.tendstoDef]; norm_num
  have matrix_linear_eq_lem_9940 : tendstoDef sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [ArtinDedekindLSeries.ConvexMeasureNs1482.tendstoDef]; norm_num
  have core_arithmetic_eq_lem_2660 : tendstoDef sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_2660]
  generalize h_step_hyp_60652 : sc.T = T at hM hΛ h_le_hyp_12414 ⊢
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_le_hyp_12414
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_norm_lt_hyp_22
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) h_norm_lt_hyp_22
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := h_le_hyp_12414
    have matrix_linear_eq_lem_8308 : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := matrix_linear_eq_lem_8308
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add val_fld_2864]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos val_fld_2864 _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg val_fld_2864.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have det_eq_lem_132 : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact det_eq_lem_132
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have val_fld_1674 : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have matrix_linear_eq_lem_5150 : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add val_fld_2864]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg val_fld_2864.le (-(1 / 9 : ℝ)))
    linarith
  have h_step_hyp_58010 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have h_le_hyp_8702 : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_le_hyp_12890 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg val_fld_2864.le, ← Real.rpow_mul val_fld_2864.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le]; norm_cast
  have hκ : artinGaloisDef_72 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have core_arithmetic_prop_lem_2620 : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ h_step_hyp_58010 (Real.rpow_nonneg val_fld_2864.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
      have h_finrank_eq_hyp_16 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [h_finrank_eq_hyp_16]; linarith
    rw [AnalyticZeroFree.artinGaloisDef_72, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
  have h_step_hyp_23652 : Λ * artinGaloisDef_72 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [AnalyticZeroFree.artinGaloisDef_72]; exact Real.sqrt_nonneg _
    have matrix_linear_eq_lem_5150 : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    calc Λ * artinGaloisDef_72 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_le_hyp_5262 (Real.rpow_nonneg val_fld_2864.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs486
