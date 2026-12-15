module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482WittSubspace534

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1482

theorem core_arithmetic_le_lem_5592 {lo lam : ℝ} (hlo : 0 < lo) (val_fld_4140 : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos val_fld_4140 hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have h_abs_hyp_162 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_le_hyp_14672 : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have h_lt_hyp_660 : (0 : ℝ) < k := by rw [h_le_hyp_14672]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [h_le_hyp_14672]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos val_fld_4140 h_lt_hyp_660, ?_⟩
  rw [div_le_iff₀ h_lt_hyp_660]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem core_arithmetic_le_lem_5330 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have h_dvd_hyp_98 : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) < k := by linarith
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  have h_ne_hyp_406 : (k : ℝ) ≠ 0 := h_lt_hyp_660.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one h_lt_hyp_660]; exact schemes_curves_mem_lem_272
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have core_arithmetic_eq_lem_17526 : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht schemes_curves_mem_lem_272, ?_, ?_⟩
  · have h_ne_zero_hyp_1106 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [core_arithmetic_eq_lem_17526]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [core_arithmetic_eq_lem_17526]
    nlinarith

theorem core_arithmetic_eq_lem_25782 {lam : ℝ} (val_fld_4140 : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    wittSubspaceDef_534 (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have h_ne_hyp_406 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold wittSubspaceDef_534
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end AnalyticZeroFree.ConvexMeasureNs1482
