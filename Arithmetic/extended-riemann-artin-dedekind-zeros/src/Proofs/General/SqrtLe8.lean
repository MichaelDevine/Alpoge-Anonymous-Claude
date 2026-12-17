module
public import Proofs.General.LogSqrtLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem aux_lem_15491 {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (h_step_36804 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925) (h_step_6475 : 0 ≤ o) (h_step_6791 : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.aux_sym_5686
  have aux_sym_4786 := b.aux_lt_lem_14
  have aux_sym_10464 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_40367 : 100 * T ≤ h := by linarith [b.fld_2143, mul_le_mul_of_nonneg_right hT aux_sym_4786.le]
  have h_step_13718 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_step_36804 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_33467 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.aux_sym_1209
  have h_step_33832 : 2 * K ^ 2 ≤ Θ := by linarith [b.fld_1772, b.aux_sym_1813, b.fld_583, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have aux_sym_9449 := Real.sqrt_nonneg (rr + 1)
  have aux_sym_4050 := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.fld_568]
  have h_step_12115 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [aux_sym_4050] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.fld_583]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_step_33832 (by linarith)
    nlinarith
  have h_step_44898 : 0 ≤ T⁻¹ := inv_nonneg.mpr aux_sym_4786.le
  have h_step_54353 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have h_step_46969 : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt aux_sym_4786), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) h_step_44898]
  have h_step_23625 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_step_12115 h_step_6475
  have h_step_2236 : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left h_step_46969 hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h_step_27469 : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.aux_le_lem_687 (by positivity)
  have h_step_11874 : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_17156 : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux_sym_6595 : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have aux_sym_8197 : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.aux_le_lem_687]

theorem sqrt_le_lem_76 {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (h_step_36804 : 1 ≤ ρ) (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925)
    (h_step_6475 : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.aux_sym_5686
  have aux_sym_4786 := b.aux_lt_lem_14
  have aux_sym_10464 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_40367 : 100 * T ≤ h := by linarith [b.fld_2143, mul_le_mul_of_nonneg_right hT aux_sym_4786.le]
  have h_step_13718 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_step_36804 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_33467 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.aux_sym_1209
  have h_step_33832 : 2 * K ^ 2 ≤ Θ := by linarith [b.fld_1772, b.aux_sym_1813, b.fld_583, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have aux_sym_9449 := Real.sqrt_nonneg (rr + 1)
  have aux_sym_4050 := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.fld_568]
  have h_step_12115 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [aux_sym_4050] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.fld_583]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_step_33832 (by linarith)
    nlinarith
  have h_step_44898 : 0 ≤ T⁻¹ := inv_nonneg.mpr aux_sym_4786.le
  have h_step_54353 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have h_step_23625 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_step_12115 h_step_6475
  have h_step_52409 : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans h_step_33467.le) hK0
  have hs : Θ ≤ s := by simpa using b.aux_le_lem_8722 (k := 1) (by norm_num)
  have aux_sym_4074 : s ≤ s ^ 10000 := b.aux_le_lem_1259 (by norm_num)
  have h_step_49251 : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.aux_lem_6498]; norm_num
  have h_step_48103 : 2 * K ≤ Θ := by nlinarith [b.fld_1772, b.aux_sym_1813, b.fld_583, b.fld_568]
  have h_step_14280 : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_44898
  have aux_sym_5406 : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have aux_sym_8600 : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have h_step_47732 : 0 ≤ K * T⁻¹ := mul_nonneg hK0 h_step_44898
  rw [aux_sym_5406]
  linarith

theorem aux_le_lem_10380 {a ρ : ℝ} (ha : a = 7 / 5 * h) (h_step_36804 : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.aux_sym_5686
  have aux_sym_4786 := b.aux_lt_lem_14
  have aux_sym_10464 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_40367 : 100 * T ≤ h := by linarith [b.fld_2143, mul_le_mul_of_nonneg_right hT aux_sym_4786.le]
  have h_step_13718 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_step_36804 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_33467 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base
