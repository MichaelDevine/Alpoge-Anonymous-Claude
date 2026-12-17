module
public import Proofs.Measure.MeasureGaloisNumberField339

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs62
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_le_lem_185 {T T₂ e₁ e₂ G₁ G₂ aux_sym_9065 : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (h_step_17906 : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (aux_sym_10160 : aux_sym_9065 ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * aux_sym_9065 * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ aux_sym_9065 ≤ T₂ := by
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have h_step_29822 : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ aux_sym_9572
  have h_step_39206 : (0:ℝ) < T₂ := by linarith
  have h_step_44183 : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_8951 : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_10464 : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_2708 : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_31682 : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have h_step_32782 : (10000:ℝ) ≤ T₂ := by linarith
  have aux_sym_6804 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have aux_sym_6653 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_38920 : (N:ℝ) ≤ T₂ := hN.trans (aux_sym_8951.trans h_step_44183)
  have h_step_20872 : 0 ≤ e₂ := by rw [he₂]; positivity
  have h_step_25182 : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_step_15279 : (0:ℝ) < T₂ ^ 10 := by positivity
  have h_step_38418 : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have h_step_46455 : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ h_step_29822 (by norm_num)
  have aux_sym_6793 : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) h_step_38920 aux_sym_6804 h_step_39206.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one h_step_15279).2 aux_sym_6793
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [h_step_38418]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h h_step_20872
      _ = e₂ := one_mul _
  have h_step_24611 : e₂ ≤ 1 / 100 := h_step_17906.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg aux_sym_6804 h_step_25182
  have h_step_54695 : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have h_step_4401 : aux_sym_9065 ^ 2 ≤ T := by
    rcases le_total (aux_sym_9065 ^ 2) 1 with h | h
    · linarith
    · calc aux_sym_9065 ^ 2 ≤ (aux_sym_9065 ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = aux_sym_9065 ^ 10 := by ring
        _ ≤ T := aux_sym_10160
  have aux_sym_9796 : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ aux_sym_6804 hN 4
  have h_step_34892 : 2500 * aux_sym_9065 ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * aux_sym_9065 ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) h_step_4401 (sq_nonneg _) (by positivity)
    have h2 : 2500 * aux_sym_9065 ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 aux_sym_9796 (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have aux_sym_5488 : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
  have h_step_47979 : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) aux_sym_5488 (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ h_step_29822 (by norm_num)
    linarith
  have h_step_34065 : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ h_step_15279 (pow_le_pow_right₀ h_step_29822 (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * aux_sym_9065 * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * aux_sym_9065 ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right h_step_34892 (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ h_step_29822)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul h_step_47979 h_step_34065 h_step_25182 (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total aux_sym_9065 1 with h | h
    · linarith
    · nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs62
