import Proofs.WittSubspace.FLogNorm

noncomputable section
namespace Arithmetic2.F

lemma norm_le_lem_506 (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖wittSubspaceDef_320 X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖wittSubspaceDef_320 X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold wittSubspaceDef_320
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma norm_le_lem_114 (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖wittSubspaceDef_320 Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖wittSubspaceDef_320 Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold wittSubspaceDef_320
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have h_mem_hyp_2608 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma norm_le_lem_664 (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖wittSubspaceDef_320^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have h_norm_lt_hyp_22 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using norm_le_lem_506 X (by linarith)
  | succ m ih =>
    intro hm
    have h_le_hyp_6356 := ih (by omega)
    set Y := wittSubspaceDef_320^[m + 1] X with h_step_hyp_54166
    have deriv_coeff_nat_deg_le_lem_6 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h_norm_lt_hyp_42 : 0 < ‖X‖ := by linarith
    have h_mem_hyp_2608 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have h_step_hyp_32108 : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have core_arithmetic_exists_lem_630 : wittSubspaceDef_320^[m + 1 + 1] X = wittSubspaceDef_320 Y := by
      rw [Function.iterate_succ_apply']
    rw [core_arithmetic_exists_lem_630]
    have := norm_le_lem_114 Y h_step_hyp_32108
    calc ‖wittSubspaceDef_320 Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem core_arithmetic_exists_lem_1070 : IsNormLePred24 := by
  intro d z i j hij h_lt_hyp_170 h_eq_hyp_6070
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := wittSubspaceDef_320^[i] z with h_step_hyp_53260
  have hb := norm_le_lem_664 d X h_eq_hyp_6070 m hm
  have h_norm_lt_hyp_22 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have h_norm_lt_hyp_42 : 0 < ‖X‖ := by linarith
  have h_mem_hyp_2608 : 0 ≤ ‖wittSubspaceDef_320^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end Arithmetic2.F
