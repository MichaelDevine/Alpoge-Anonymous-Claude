import Proofs.NumberField.NumberFieldPlaceFinrank22

noncomputable section
namespace aux_sym_5167.F

lemma norm_le_of_complex_lem_85 (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖auxDef_3873 X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖auxDef_3873 X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold auxDef_3873
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma norm_le_of_complex_lem_19 (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖auxDef_3873 Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖auxDef_3873 Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold auxDef_3873
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have h_step_33655 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma norm_le_of_complex_lem_114 (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖auxDef_3873^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have h_step_17156 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using norm_le_of_complex_lem_85 X (by linarith)
  | succ m ih =>
    intro hm
    have h_step_22851 := ih (by omega)
    set Y := auxDef_3873^[m + 1] X with h_step_47949
    have aux_sym_5406 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h_step_24650 : 0 < ‖X‖ := by linarith
    have h_step_33655 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have h_step_28320 : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have aux_sym_5024 : auxDef_3873^[m + 1 + 1] X = auxDef_3873 Y := by
      rw [Function.iterate_succ_apply']
    rw [aux_sym_5024]
    have := norm_le_of_complex_lem_19 Y h_step_28320
    calc ‖auxDef_3873 Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem aux_lem_26215 : complexNormDef_17 := by
  intro d z i j hij h_step_4516 h_step_34892
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := auxDef_3873^[i] z with h_step_47152
  have hb := norm_le_of_complex_lem_114 d X h_step_34892 m hm
  have h_step_17156 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have aux_sym_5406 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have h_step_24650 : 0 < ‖X‖ := by linarith
  have h_step_33655 : 0 ≤ ‖auxDef_3873^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end aux_sym_5167.F
