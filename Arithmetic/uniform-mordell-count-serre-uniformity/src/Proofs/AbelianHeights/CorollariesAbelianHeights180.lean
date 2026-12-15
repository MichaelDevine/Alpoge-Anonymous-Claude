module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart92

@[expose] public section

namespace Corollaries

open AbcStatement Real

private def abelianHeightsDef_180 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma combinatorics_graph_le_lem_1352 : abelianHeightsDef_344 = abelianHeightsDef_180 160 := rfl

private lemma abelian_heights_le_lem_1152 : abelianHeightsDef_732 = abelianHeightsDef_180 2170 := rfl

private lemma abelian_heights_le_lem_900 {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ abelianHeightsDef_180 k := by
  unfold abelianHeightsDef_180
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma abelian_heights_le_lem_372 {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have diff_on_diff_exists_lem_8 : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have h_step_hyp_13094 : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma abelian_heights_le_of_prime_lem_16 (hN : AbelianHeightsNs352.IsAbelianHeightsEqPred246) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h_norm_lt_hyp_22 : 2 ^ 16 ≤ p) (h_eq_hyp_6070 : ¬ IsMatrixZmodExistsPred4 W p) :
    IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) h_norm_lt_hyp_22
  have h := hN F W p hΔ hp h3 h_eq_hyp_6070
  have h80 := abelian_heights_le_lem_372 h_norm_lt_hyp_22
  simp only [AbelianHeightsNs352.abelianHeightsDef_430, Nat.cast_ofNat] at h
  linarith

theorem abelian_heights_le_lem_182 : IsCoreArithmeticEqPred1140 := by
  intro hN F _ _ W p hΔ hp h_step_hyp_7972 _ h_eq_hyp_6070
  have h_norm_lt_hyp_22 : 2 ^ 16 ≤ p := by
    rw [combinatorics_graph_le_lem_1352] at h_step_hyp_7972
    exact le_trans (abelian_heights_le_lem_900 (by norm_num)) h_step_hyp_7972
  exact abelian_heights_le_of_prime_lem_16 hN W hΔ hp h_norm_lt_hyp_22 h_eq_hyp_6070

theorem abelian_heights_le_lem_198 : IsCoreArithmeticEqPred1808 := by
  intro hN F _ _ W p hΔ hp h_step_hyp_7972 _ h_eq_hyp_6070
  have h_norm_lt_hyp_22 : 2 ^ 16 ≤ p := by
    rw [abelian_heights_le_lem_1152] at h_step_hyp_7972
    exact le_trans (abelian_heights_le_lem_900 (by norm_num)) h_step_hyp_7972
  exact abelian_heights_le_of_prime_lem_16 hN W hΔ hp h_norm_lt_hyp_22 h_eq_hyp_6070

end Corollaries
