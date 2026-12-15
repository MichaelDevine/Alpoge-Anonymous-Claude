module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1648
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem log_le_lem_292 (sc : CoreArithmeticNs3364) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [Finset.not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.prop_fld_2172 P hP) (sc.computable_exists_lem_38 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.log_le_fld_60
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem log_le_lem_20 {T X R₀ β sumDef_210 K n K₀ : ℝ} (hT : 100 ≤ T) (hX : sumDef_210 * T ^ 3 = X) (h_mem_hyp_1064 : 1 ≤ sumDef_210)
    (hR : 1 ≤ R₀) (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) (hK₀ : 0 ≤ K₀)
    (h_le_hyp_13116 : K₀ ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + K₀ * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + sumDef_210⁻¹ / 10 ≤ 7 / 10 * sumDef_210⁻¹ ∧
    (K * n + 1) * X⁻¹ + sumDef_210⁻¹ / 10 ≤ sumDef_210⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have h_step_hyp_61424 : 0 < X := by rw [← hX]; positivity
  have h_step_hyp_38152 : X⁻¹ = sumDef_210⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * sumDef_210⁻¹ := by
    rw [h_step_hyp_38152]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (sumDef_210⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * sumDef_210⁻¹ := by ring
      _ ≤ 1 / 50 * sumDef_210⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have diff_on_diff_exists_lem_8 : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have hX1 : 1 ≤ X := by rw [← hX]; exact one_le_mul_of_one_le_of_one_le h_mem_hyp_1064 (one_le_pow₀ val_fld_5822)
    have h_le_hyp_668 : R₀ ≤ R₀ ^ 2 := by nlinarith
    have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by
      have : 0 ≤ β * T * R₀ := by positivity
      nlinarith
    have h2 : K₀ * N * S * Real.log (2 * S / X⁻¹) ≤ K₀ * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
    have h3 : K₀ * N * S * (2 * S * X) ≤ T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h_eq_hyp_9622 : T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) = 144 * (T ^ 7 * R₀ ^ 2 * X) := by
      ring
    have hA : 0 ≤ T ^ 7 * R₀ ^ 2 * X := by positivity
    have e1 : T ^ 7 * R₀ ^ 2 * X ≤ β * (T ^ 7 * R₀ ^ 2 * X) := le_mul_of_one_le_left hA hβ
    have e2 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by
      have a1 : T ^ 3 ≤ T ^ 7 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      have a2 : T ^ 3 * R₀ ≤ T ^ 7 * R₀ ^ 2 := mul_le_mul a1 h_le_hyp_668 (by positivity) (by positivity)
      have a3 : T ^ 7 * R₀ ^ 2 ≤ T ^ 7 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
      have polynomial_rings_le_lem_1128 : β * (T ^ 3 * R₀) ≤ β * (T ^ 7 * R₀ ^ 2 * X) :=
        mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
      nlinarith
    have matrix_linear_eq_lem_9940 : (146 : ℝ) * (β * (T ^ 7 * R₀ ^ 2 * X)) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
      have val_fld_5644 : (146 : ℝ) ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢; linarith
      have hB : 0 ≤ β * (T ^ 7 * R₀ ^ 2 * X) := by positivity
      have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 3 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right val_fld_5644 hB
    linarith
  · have hk := hNX
    have hy : 0 < sumDef_210⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < sumDef_210⁻¹ := by positivity
    nlinarith

theorem convex_measure_le_lem_2928 {T sumDef_210 : ℝ} (hT : 100 ≤ T) (h_mem_hyp_1064 : 1 ≤ sumDef_210) :
    4 * artinGaloisDef_72 (2 * (sumDef_210 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * sumDef_210⁻¹ := by
  have hy0 : 0 < sumDef_210⁻¹ := by positivity
  have hy1 : sumDef_210⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_mem_hyp_1064
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_step_hyp_4510 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := sumDef_210⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (sumDef_210 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have h_norm_le_hyp_32 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h_lt_hyp_562 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by
    have mvpoly_poly_eq_lem_1986 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul h_norm_le_hyp_32 h_lt_hyp_562 (by positivity) (by positivity)
    have polynomial_rings_eq_lem_4406 : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [h_step_hyp_45322]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h_step_hyp_45322]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [h_step_hyp_45322]; ring, h_step_hyp_4510, mul_one]
  have core_arithmetic_prop_lem_2620 : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul h_norm_le_hyp_32 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold artinGaloisDef_72
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem convex_measure_le_lem_4148 {T X R₀ β sumDef_210 N S B : ℝ} (hT : 100 ≤ T) (hX : sumDef_210 * T ^ 3 = X) (h_mem_hyp_1064 : 1 ≤ sumDef_210) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (sumDef_210⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_3804 : sumDef_210 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822)
  have log_height_le_lem_26 : 8 * S * N ^ 3 * B / (sumDef_210⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * sumDef_210 ^ 3) := by
    have : sumDef_210 ≠ 0 := by positivity
    field_simp; ring
  rw [log_height_le_lem_26]
  have h1 : 8 * S * N ^ 3 * B * (1000 * sumDef_210 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have h_step_hyp_61424 : 0 ≤ X := by rw [← hX]; positivity
    have h_step_hyp_14068 : 0 ≤ R₀ := by linarith
    have h_ne_zero_hyp_1696 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have h_step_hyp_61424 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

theorem convex_measure_lt_of_measurable_lem {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : ConvexMeasureNs1910 n (core_arithmetic_prop_of_matrix_lem j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold core_arithmetic_prop_of_matrix_lem; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold core_arithmetic_prop_of_matrix_lem; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold core_arithmetic_prop_of_matrix_lem
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold core_arithmetic_prop_of_matrix_lem; funext μ; simp [show ¬ m < j by omega]

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1648
