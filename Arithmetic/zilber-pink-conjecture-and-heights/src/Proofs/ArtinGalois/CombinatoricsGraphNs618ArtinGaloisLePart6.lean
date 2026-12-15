module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExistsPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3306 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_step_hyp_61424 : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h_le_hyp_6192 : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have h_eq_hyp_9622 : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right h_eq_hyp_9622 h_le_hyp_6192
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem abs_le_lem_2284 (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((coreArithmeticDef_198 ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [coreArithmeticDef_198, h0, h1, ha] <;> linarith

theorem artin_galois_eq_lem_1194 (a a' : ℤ) :
    coreArithmeticDef_198 ((a : ℤ) : 𝓞 L) 0 0 * coreArithmeticDef_198 ((a' : ℤ) : 𝓞 L) 0 1 - coreArithmeticDef_198 ((a : ℤ) : 𝓞 L) 0 1 * coreArithmeticDef_198 ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [coreArithmeticDef_198]
  ring

theorem artin_galois_le_lem_3678 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem log_le_lem_1322 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem log_le_lem_1040 {Hn k PolynomialRingsNs748 : ℕ} {T R B MatrixLinearNs1282 : ℝ} (h_norm_lt_hyp_74 : (0 : ℝ) < Hn) (h_le_hyp_14672 : (0 : ℝ) < k) (h_lt_hyp_2038 : 0 < MatrixLinearNs1282)
    (h_log_le_hyp_1018 : Real.log Hn ≤ T) (h_le_hyp_3438 : (PolynomialRingsNs748 : ℝ) ≤ R) (matrixLinearDef_1242 : (k : ℝ) + T + R + B + 1 ≤ MatrixLinearNs1282) (hB0 : 0 ≤ B)
    (h_le_hyp_1224 : (k : ℝ) * PolynomialRingsNs748 ≤ MatrixLinearNs1282) (schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k) (h_step_hyp_14068 : 0 ≤ R) :
    Real.log (2 * Hn * k * PolynomialRingsNs748) ≤ MatrixLinearNs1282 ∧ Real.log (2 * Hn * ((k : ℝ) * PolynomialRingsNs748 + 1)) ≤ 2 * MatrixLinearNs1282 := by
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * PolynomialRingsNs748) ≤ MatrixLinearNs1282 := by
    rcases Nat.eq_zero_or_pos PolynomialRingsNs748 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_lt_hyp_2038.le
    · have h_le_hyp_9978 : (1 : ℝ) ≤ PolynomialRingsNs748 := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_norm_lt_hyp_74) h_le_hyp_14672).ne' (lt_of_lt_of_le one_pos h_le_hyp_9978).ne',
        Real.log_mul (mul_pos two_pos         h_norm_lt_hyp_74).ne' h_le_hyp_14672.ne', Real.log_mul two_ne_zero h_norm_lt_hyp_74.ne']
      have abs_exists_lem_148 := Real.log_le_sub_one_of_pos h_le_hyp_14672
      have primeDef_224 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_le_hyp_9978)
      linarith only [sqrtNormIntegralDef, abs_exists_lem_148, primeDef_224, h_log_le_hyp_1018, h_le_hyp_3438, matrixLinearDef_1242, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * PolynomialRingsNs748 + 1)) ≤ 2 * MatrixLinearNs1282 := by
    have hp1 : (0 : ℝ) < (k : ℝ) * PolynomialRingsNs748 + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos h_norm_lt_hyp_74).ne' hp1.ne', Real.log_mul two_ne_zero h_norm_lt_hyp_74.ne']
    have core_arithmetic_le_lem_1308 := Real.log_le_sub_one_of_pos hp1
    linarith only [sqrtNormIntegralDef, core_arithmetic_le_lem_1308, h_log_le_hyp_1018, h_le_hyp_1224, matrixLinearDef_1242, schemes_curves_mem_lem_272, h_step_hyp_14068, hB0]
  exact ⟨hL, hL2⟩

theorem artin_galois_le_lem_2788 {D c B MatrixLinearNs1282 K Λ k T R : ℝ} (hK : K = 1 / (8 * MatrixLinearNs1282)) (h_le_hyp_3292 : 300 ≤ MatrixLinearNs1282) (hΛ : MatrixLinearNs1282 ^ 10 ≤ Λ)
    (h_le_hyp_9446 : c ≤ MatrixLinearNs1282) (matrixLinearDef_1242 : k + T + R + B + 1 ≤ MatrixLinearNs1282) (schemes_curves_mem_lem_272 : 1 ≤ k) (h_step_hyp_14068 : 0 ≤ R) (val_fld_2864 : 0 ≤ T) (hS1 : 1 ≤ MatrixLinearNs1282)
    (val_fld_3972 : MatrixLinearNs1282 ≤ MatrixLinearNs1282 ^ 4) (h_card_le_hyp_84 : 0 ≤ D) (h_le_hyp_2340 : D ≤ MatrixLinearNs1282) (h_lt_hyp_2038 : 0 < MatrixLinearNs1282) :
    D * (B + 4 * MatrixLinearNs1282 ^ 4 + c * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine artin_galois_le_lem_3306 h_le_hyp_3292 hΛ ?_
  have e : c * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4)) = c * (8 * MatrixLinearNs1282 ^ 2) := by ring
  have h_dvd_hyp_98 : c * (8 * MatrixLinearNs1282 ^ 2) ≤ MatrixLinearNs1282 * (8 * MatrixLinearNs1282 ^ 2) := mul_le_mul_of_nonneg_right h_le_hyp_9446 (by positivity)
  have h_le_hyp_13818 : B ≤ MatrixLinearNs1282 := by linarith only [matrixLinearDef_1242, schemes_curves_mem_lem_272, h_step_hyp_14068, val_fld_2864]
  have complex_analytic_lt_lem_12 : MatrixLinearNs1282 ^ 3 ≤ MatrixLinearNs1282 ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have matrix_linear_eq_lem_9940 : MatrixLinearNs1282 * (8 * MatrixLinearNs1282 ^ 2) = 8 * MatrixLinearNs1282 ^ 3 := by ring
  have core_arithmetic_prop_lem_2620 : B + 4 * MatrixLinearNs1282 ^ 4 + c * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4)) ≤ 13 * MatrixLinearNs1282 ^ 4 := by
    linarith only [e, h_dvd_hyp_98, matrix_linear_eq_lem_9940, complex_analytic_lt_lem_12, h_le_hyp_13818, val_fld_3972]
  have h1 := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_card_le_hyp_84
  have h2 : D * (13 * MatrixLinearNs1282 ^ 4) ≤ MatrixLinearNs1282 * (13 * MatrixLinearNs1282 ^ 4) := mul_le_mul_of_nonneg_right h_le_hyp_2340 (by positivity)
  have matrix_linear_eq_lem_8308 : MatrixLinearNs1282 * (13 * MatrixLinearNs1282 ^ 4) = 13 * MatrixLinearNs1282 ^ 5 := by ring
  have h_le_hyp_344 : MatrixLinearNs1282 ^ 5 ≤ MatrixLinearNs1282 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, matrix_linear_eq_lem_8308, h_le_hyp_344, pow_nonneg h_lt_hyp_2038.le 6]

theorem artin_galois_le_lem_160 {k r s c l S B : ℝ} (h_le_hyp_9446 : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (h_lt_hyp_2038 : 0 < S)
    (h_ne_hyp_148 : 1 ≤ c) (hL : l ≤ S) (h_sum_hyp_326 : s ≤ k * B) (hBS : k * B ≤ S) (h_le_hyp_1224 : k * r ≤ S) (hs0 : 0 ≤ s)
    (h_ne_zero_hyp_608 : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul h_le_hyp_9446 hsq (sq_nonneg _) h_lt_hyp_2038.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [h_ne_hyp_148]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb h_lt_hyp_2038.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have core_arithmetic_prop_lem_2620 : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, h_sum_hyp_326, hBS]
  have h_le_hyp_2840 : 2 * k * r ≤ 2 * S := by linarith only [h_le_hyp_1224]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right h_le_hyp_2840 (by linarith only [hs0, h_ne_zero_hyp_608])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by linarith only [h_lt_hyp_2038])

end AnalyticZeroFree.Field.Quantitative
