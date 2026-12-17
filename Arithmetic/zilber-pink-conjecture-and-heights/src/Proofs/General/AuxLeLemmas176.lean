module
public import Proofs.Measure.MeasurableMeasureIntegrable80

@[expose] public section

noncomputable section
namespace aux_sym_9833.aux_sym_7357

theorem aux_le_lem_8805 {lo lam : ℝ} (hlo : 0 < lo) (aux_sym_6910 : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos aux_sym_6910 hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have h_step_53201 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_step_53081 : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have h_step_17142 : (0 : ℝ) < k := by rw [h_step_53081]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [h_step_53081]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos aux_sym_6910 h_step_17142, ?_⟩
  rw [div_le_iff₀ h_step_17142]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem aux_le_lem_8295 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have h_step_21241 : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have aux_sym_6640 : (1 : ℝ) < k := by linarith
  have h_step_17142 : (0 : ℝ) < k := by linarith
  have h_step_50454 : (k : ℝ) ≠ 0 := h_step_17142.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one h_step_17142]; exact aux_sym_6640
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have aux_sym_7550 : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht aux_sym_6640, ?_, ?_⟩
  · have h_step_30122 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [aux_sym_7550]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [aux_sym_7550]
    nlinarith

theorem aux_eq_lem_16629 {lam : ℝ} (aux_sym_6910 : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    aux_sym_5421 (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have h_step_50454 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold aux_sym_5421
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end aux_sym_9833.aux_sym_7357
