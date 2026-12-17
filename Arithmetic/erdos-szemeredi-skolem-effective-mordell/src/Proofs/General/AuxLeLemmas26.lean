import Proofs.Measure.MeasureMvpolyTrace

namespace aux_sym_5167.AuxNs6095

private theorem aux_le_lem_2458 (b n : ℕ) (a e σ : ℝ) (hb' : (1 : ℝ) ≤ b) (hn' : (1 : ℝ) ≤ n)
    (he0 : 0 < e) (he : e ≤ 1 / 4) (ha : 3 ≤ a) (hσ : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ) :
    80 * b ≤ e / (2 * b) * (e / (2 * b) / (n * a) * σ) ∧
    8 * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) ≤ e / (2 * b) / (n * a) * σ ∧
    2 * b * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) = e * (e / (2 * b) / (n * a) * σ) ∧
    24 * (e / (2 * b) / (n * a) * σ) ≤ σ ∧ 3 * σ ≤ n * a * σ ∧
    8 * b * (n * a * σ * (e / (2 * b) / (n * a) * σ)) ≤ σ ^ 2 ∧ 1000 * b * n ≤ σ ∧
    b * (σ ^ 2 + e / (2 * b) * (e / (2 * b) / (n * a) * σ) + 2) < σ ^ 3 := by
  set N := e / (2 * b) / (n * a) * σ with h_step_50861
  set Δ := e / (2 * b) * N with h_step_41132
  have aux_sym_989 : (0 : ℝ) < b := by linarith
  have ha0 : 0 < a := by linarith
  have hna : (3 : ℝ) ≤ n * a := by nlinarith
  have hK : 320 * (b : ℝ) ^ 3 * n * a ≤ e ^ 2 * σ := by
    rwa [div_le_iff₀ (by positivity), mul_comm σ] at hσ
  have h_step_41279 : 0 < σ := by
    have : 0 < e ^ 2 * σ := lt_of_lt_of_le (by positivity) hK
    exact pos_of_mul_pos_right this (by positivity)
  have hN : N = e * σ / (2 * b * (n * a)) := by rw [h_step_50861]; field_simp
  have hΔ : Δ = e ^ 2 * σ / (4 * b ^ 2 * (n * a)) := by rw [h_step_41132, h_step_50861]; field_simp; ring
  have aux_sym_6804 : 0 ≤ N := by positivity
  have hu : e / (2 * b) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_step_36861 : 24 * N ≤ σ := by
    rw [hN, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb' h_step_41279.le]
  have h_step_52102 : (b : ℝ) ≤ b ^ 3 := by nlinarith
  have h_step_55411 : 15360 * (b : ℝ) * n ≤ σ := by
    have aux_sym_5187 : e ^ 2 ≤ 1 / 16 := by nlinarith
    have : 16 * (320 * (b : ℝ) ^ 3 * n * a) ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_5187 h_step_41279.le]
    nlinarith [mul_le_mul_of_nonneg_right h_step_52102 (by positivity : (0 : ℝ) ≤ n)]
  have h_step_28455 : 8 * Δ ≤ N := by rw [h_step_41132]; nlinarith
  refine ⟨?_, h_step_28455, ?_, h_step_36861, by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith
  · rw [h_step_41132]; field_simp
  · rw [hN]
    have : n * a * σ * (e * σ / (2 * b * (n * a))) = e * σ ^ 2 / (2 * b) := by field_simp
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ b * σ ^ 2)]
  · have hσ1 : 15360 * (b : ℝ) ≤ σ := by nlinarith
    have h_step_41326 : Δ ≤ σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hσ1 h_step_41279.le]

theorem aux_lem_28333 : auxDef_5179 := by
  intro b n a e σ P hS hP
  subst hP
  obtain ⟨hb, hn, ⟨he0, he⟩, ⟨ha, -⟩, hσ⟩ := hS
  exact aux_le_lem_2458 b n a e σ (by exact_mod_cast hb) (by exact_mod_cast hn) he0 he ha hσ

end aux_sym_5167.AuxNs6095
