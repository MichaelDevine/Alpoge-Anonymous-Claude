import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

namespace Arithmetic2.EffectiveAbcEngine

private theorem core_arithmetic_le_lem_1682 (b n : ℕ) (a e σ : ℝ) (hb' : (1 : ℝ) ≤ b) (hn' : (1 : ℝ) ≤ n)
    (he0 : 0 < e) (he : e ≤ 1 / 4) (ha : 3 ≤ a) (hσ : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ) :
    80 * b ≤ e / (2 * b) * (e / (2 * b) / (n * a) * σ) ∧
    8 * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) ≤ e / (2 * b) / (n * a) * σ ∧
    2 * b * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) = e * (e / (2 * b) / (n * a) * σ) ∧
    24 * (e / (2 * b) / (n * a) * σ) ≤ σ ∧ 3 * σ ≤ n * a * σ ∧
    8 * b * (n * a * σ * (e / (2 * b) / (n * a) * σ)) ≤ σ ^ 2 ∧ 1000 * b * n ≤ σ ∧
    b * (σ ^ 2 + e / (2 * b) * (e / (2 * b) / (n * a) * σ) + 2) < σ ^ 3 := by
  set N := e / (2 * b) / (n * a) * σ with h_step_hyp_57466
  set Δ := e / (2 * b) * N with h_step_hyp_46558
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by linarith
  have ha0 : 0 < a := by linarith
  have hna : (3 : ℝ) ≤ n * a := by nlinarith
  have hK : 320 * (b : ℝ) ^ 3 * n * a ≤ e ^ 2 * σ := by
    rwa [div_le_iff₀ (by positivity), mul_comm σ] at hσ
  have h_le_hyp_11494 : 0 < σ := by
    have : 0 < e ^ 2 * σ := lt_of_lt_of_le (by positivity) hK
    exact pos_of_mul_pos_right this (by positivity)
  have hN : N = e * σ / (2 * b * (n * a)) := by rw [h_step_hyp_57466]; field_simp
  have hΔ : Δ = e ^ 2 * σ / (4 * b ^ 2 * (n * a)) := by rw [h_step_hyp_46558, h_step_hyp_57466]; field_simp; ring
  have val_fld_4070 : 0 ≤ N := by positivity
  have hu : e / (2 * b) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_le_hyp_10342 : 24 * N ≤ σ := by
    rw [hN, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb' h_le_hyp_11494.le]
  have h_mem_hyp_4052 : (b : ℝ) ≤ b ^ 3 := by nlinarith
  have h_step_hyp_62584 : 15360 * (b : ℝ) * n ≤ σ := by
    have matrix_linear_eq_lem_6442 : e ^ 2 ≤ 1 / 16 := by nlinarith
    have : 16 * (320 * (b : ℝ) ^ 3 * n * a) ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right matrix_linear_eq_lem_6442 h_le_hyp_11494.le]
    nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_4052 (by positivity : (0 : ℝ) ≤ n)]
  have h_le_hyp_7940 : 8 * Δ ≤ N := by rw [h_step_hyp_46558]; nlinarith
  refine ⟨?_, h_le_hyp_7940, ?_, h_le_hyp_10342, by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith
  · rw [h_step_hyp_46558]; field_simp
  · rw [hN]
    have : n * a * σ * (e * σ / (2 * b * (n * a))) = e * σ ^ 2 / (2 * b) := by field_simp
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ b * σ ^ 2)]
  · have hσ1 : 15360 * (b : ℝ) ≤ σ := by nlinarith
    have h_le_hyp_11504 : Δ ≤ σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hσ1 h_le_hyp_11494.le]

theorem core_arithmetic_eq_lem_21930 : IsPolynomialRingsLePred68 := by
  intro b n a e σ P hS hP
  subst hP
  obtain ⟨hb, hn, ⟨he0, he⟩, ⟨ha, -⟩, hσ⟩ := hS
  exact core_arithmetic_le_lem_1682 b n a e σ (by exact_mod_cast hb) (by exact_mod_cast hn) he0 he ha hσ

end Arithmetic2.EffectiveAbcEngine
