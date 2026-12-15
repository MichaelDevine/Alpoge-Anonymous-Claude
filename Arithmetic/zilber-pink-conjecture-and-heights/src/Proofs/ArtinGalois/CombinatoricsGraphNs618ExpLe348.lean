module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_le_lem_348 {T T₂ e₁ e₂ G₁ G₂ artinGaloisDef_1328 : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (h_le_hyp_4978 : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (prop_fld_2202 : artinGaloisDef_1328 ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * artinGaloisDef_1328 * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ artinGaloisDef_1328 ≤ T₂ := by
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have h_le_hyp_8326 : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ val_fld_5822
  have h_lt_hyp_1614 : (0:ℝ) < T₂ := by linarith
  have h_le_hyp_12290 : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have val_fld_5458 : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have val_fld_6406 : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have val_fld_1524 : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_step_hyp_35912 : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_hyp_9198 : (10000:ℝ) ≤ T₂ := by linarith
  have val_fld_4070 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have core_arithmetic_exists_lem_828 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_hyp_44056 : (N:ℝ) ≤ T₂ := hN.trans (val_fld_5458.trans h_le_hyp_12290)
  have h_eq_hyp_3684 : 0 ≤ e₂ := by rw [he₂]; positivity
  have h_le_hyp_7030 : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_ne_zero_hyp_532 : (0:ℝ) < T₂ ^ 10 := by positivity
  have h_step_hyp_43504 : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have h_le_hyp_12912 : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ h_le_hyp_8326 (by norm_num)
  have artin_galois_eq_lem_6348 : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) h_step_hyp_44056 val_fld_4070 h_lt_hyp_1614.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one h_ne_zero_hyp_532).2 artin_galois_eq_lem_6348
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [h_step_hyp_43504]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h h_eq_hyp_3684
      _ = e₂ := one_mul _
  have h_le_hyp_6846 : e₂ ≤ 1 / 100 := h_le_hyp_4978.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg val_fld_4070 h_le_hyp_7030
  have h_eq_hyp_9582 : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have h_eq_hyp_720 : artinGaloisDef_1328 ^ 2 ≤ T := by
    rcases le_total (artinGaloisDef_1328 ^ 2) 1 with h | h
    · linarith
    · calc artinGaloisDef_1328 ^ 2 ≤ (artinGaloisDef_1328 ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = artinGaloisDef_1328 ^ 10 := by ring
        _ ≤ T := prop_fld_2202
  have val_fld_5996 : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ val_fld_4070 hN 4
  have h_eq_hyp_6070 : 2500 * artinGaloisDef_1328 ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * artinGaloisDef_1328 ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) h_eq_hyp_720 (sq_nonneg _) (by positivity)
    have h2 : 2500 * artinGaloisDef_1328 ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 val_fld_5996 (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have has_deriv_eq_lem_62 : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
  have h_step_hyp_54196 : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) has_deriv_eq_lem_62 (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ h_le_hyp_8326 (by norm_num)
    linarith
  have h_le_hyp_9570 : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ h_ne_zero_hyp_532 (pow_le_pow_right₀ h_le_hyp_8326 (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * artinGaloisDef_1328 * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * artinGaloisDef_1328 ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right h_eq_hyp_6070 (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ h_le_hyp_8326)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul h_step_hyp_54196 h_le_hyp_9570 h_le_hyp_7030 (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total artinGaloisDef_1328 1 with h | h
    · linarith
    · nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs904
