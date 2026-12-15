module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2112

open AnalyticZeroFree PlacedTensorLiouville CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CutOutInWeight

theorem coreArithmeticDef_60 : ∃ c : ℕ, ∀ {sc : CoreArithmeticNs3364} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, CombinatoricsGraphNs h η β r k₀ →
    CoreArithmeticNs2200.ConvexMeasureNs1330 c Θ sc h η M → (convexMeasureDef_68 β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 ∧
    2 / ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 ∧
    0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE h_eq_hyp_702 hβ
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := hN.val_fld_5168
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_le_hyp_3998 : 1200 * (r : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (convexMeasureDef_68 β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_hyp_1696]; nlinarith [hN.prop_fld_1198]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_2382 : 1200 * (r : ℝ) ≤ Θ := by linarith
  have prop_fld_1586 : Θ ^ 3000 ≤ sc.T := hE.prop_fld_1010
  have val_fld_5644 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) prop_fld_1586 (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have h_le_hyp_2042 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_2356 : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have h_le_hyp_13918 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) prop_fld_1586
  have h_eq_hyp_1070 : sc.T ≤ h := le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) hE.polynomial_rings_le_lem_1844
  have hρ : (convexMeasureDef_276 β r : ℝ) = (convexMeasureDef_68 β r : ℝ) + 2 * r := by simp [convexMeasureDef_276]
  have h_le_hyp_10326 : (1200 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := by rw [hρ]; nlinarith
  have h_step_hyp_932 : (convexMeasureDef_276 β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r :=
    mul_nonneg (by unfold convexMeasureDef_756; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) = 7 / 5 * h * convexMeasureDef_276 β r := by
    rw [Real.coe_toNNReal _ h_ne_zero_hyp_1368]; rfl
  have h_mem_hyp_2814 : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.prop_fld_2206
  have h_step_hyp_14776 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.prop_fld_1654
  · have hinv : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have h_le_hyp_7764 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [h_le_hyp_7764]; nlinarith
  · unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  · rw [hA]; unfold ConvexMeasureNs1482.tendstoDef
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * convexMeasureDef_276 β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (convexMeasureDef_276 β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * convexMeasureDef_276 β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * convexMeasureDef_276 β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg val_fld_2864.le _

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2112
