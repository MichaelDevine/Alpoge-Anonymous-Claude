module
public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureNnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs200

theorem aux_sym_244 : ∃ c : ℕ, ∀ {sc : AuxStruct286} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, aux_sym_25 h η β r k₀ →
    aux_sym_5838.aux_sym_6649 c Θ sc h η M → (aux_sym_637 β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 ∧
    2 / ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 ∧
    0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE h_step_4301 hβ
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_45916 : 0 < β := hN.fld_2271
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_14624 : 1200 * (r : ℝ) ≤ (aux_sym_637 β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (aux_sym_637 β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_step_45916]; nlinarith [hN.fld_1526]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have h_step_8765 : 1200 * (r : ℝ) ≤ Θ := by linarith
  have aux_sym_7601 : Θ ^ 3000 ≤ sc.T := hE.fld_1300
  have aux_sym_9278 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) aux_sym_7601 (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have h_step_7507 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have h_step_8675 : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have h_step_50349 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) aux_sym_7601
  have h_step_6216 : sc.T ≤ h := le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) hE.aux_sym_10381
  have hρ : (aux_sym_3513 β r : ℝ) = (aux_sym_637 β r : ℝ) + 2 * r := by simp [aux_sym_3513]
  have h_step_36804 : (1200 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := by rw [hρ]; nlinarith
  have h_step_771 : (aux_sym_3513 β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have h_step_37854 : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r :=
    mul_nonneg (by unfold aux_sym_9400; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) = 7 / 5 * h * aux_sym_3513 β r := by
    rw [Real.coe_toNNReal _ h_step_37854]; rfl
  have h_step_36435 : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.fld_2759
  have h_step_13020 : sc.T ≤ sc.G := sc.aux_sym_10381
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.fld_2092
  · have hinv : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have h_step_27763 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [h_step_27763]; nlinarith
  · unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  · rw [hA]; unfold aux_sym_7357.aux_decl_302
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * aux_sym_3513 β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (aux_sym_3513 β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * aux_sym_3513 β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * aux_sym_3513 β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _

end aux_sym_10207.AuxNs200.MeasureNnrealNs4
