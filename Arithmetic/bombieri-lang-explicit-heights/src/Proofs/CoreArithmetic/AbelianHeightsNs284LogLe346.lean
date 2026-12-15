import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284

private theorem log_le_lem_346 (r n : ℕ) : Real.log (coreArithmeticDef_404 r n) ≤ r * ((IsSuppCoeffNatDegLePred r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (IsSuppCoeffNatDegLePred r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold coreArithmeticDef_404
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem log_le_lem_678 (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * abelianHeightsDef_460 n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold abelianHeightsDef_460
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem core_arithmetic_le_lem_1410 : IsLogLePred12 := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ coreArithmeticDef_404 r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * abelianHeightsDef_460 n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * abelianHeightsDef_460 n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold abelianHeightsDef_460; positivity)
    exact_mod_cast this
  have h_eq_hyp_6198 := log_le_lem_346 r n
  have h_eq_hyp_1922 := log_le_lem_678 r n hn hr
  have h_step_hyp_37910 : 0 ≤ Real.log (coreArithmeticDef_404 r n) := Real.log_nonneg hR
  unfold abelianHeightsDef_112
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * abelianHeightsDef_460 n : ℕ) : ℝ)
  have h1 : (coreArithmeticDef_404 r n : ℝ) * Real.log (coreArithmeticDef_404 r n) ≤ coreArithmeticDef_404 r n * (r * ((IsSuppCoeffNatDegLePred r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h_eq_hyp_6198 (by positivity)
  have h2 : ((r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n : ℕ) : ℝ) * Real.log K ≤
      ((r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left h_eq_hyp_1922 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
