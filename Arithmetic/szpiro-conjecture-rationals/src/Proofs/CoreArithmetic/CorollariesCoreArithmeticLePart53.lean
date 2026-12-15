module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart111
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart114
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart109
public import Proofs.AbelianHeights.AbelianHeightsNs170CountAbelianHeightsIff

@[expose] public section

namespace Corollaries

open AbcStatement Real CongruenceSubgroup

private lemma core_arithmetic_le_lem_236 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : sizeRoot ε K T ≤ sizeRoot ε K N := by
  unfold sizeRoot
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma core_arithmetic_le_lem_5696 {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ sizeRoot ε K T := by
  unfold sizeRoot
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma matrix_linear_le_lem_1610 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (h_le_hyp_10528 : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * sizeRoot ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_step_hyp_8386 : (T : ℝ) ≤ N := by exact_mod_cast h_le_hyp_10528
  have diff_on_diff_exists_lem_8 : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) h_step_hyp_8386
  have h_log_height_hyp_12 : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := core_arithmetic_le_lem_236 hε hε' hK h_step_hyp_8386
  have hs0 := core_arithmetic_le_lem_5696 (ε := ε) hK T
  gcongr

theorem core_arithmetic_eq_lem_15068 : IsCoreArithmeticEqPred2642 := by
  intro h_step_hyp_36928 h_step_hyp_43640 h_step_hyp_20582 ε K hε hε' hK h_step_hyp_11966 W hΔ artin_galois_exists_of_submodule_matrix_lem N hN
  obtain ⟨L, M, f, c, D, hW, h_step_hyp_29554, hc, hP, hD, h_prod_le_hyp_10⟩ :=
    core_arithmetic_eq_lem_22970 h_step_hyp_20582 ε K hε hε' hK h_step_hyp_11966 W hΔ artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨hN1, h_le_hyp_10528⟩ := h_step_hyp_36928 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_44056 := h_step_hyp_43640 W hΔ artin_galois_exists_of_submodule_matrix_lem
  rw [← hN] at hN1 h_le_hyp_10528 h_step_hyp_44056
  have hE : IsPrimeEqZeroPred6 W (W.baseChange ℚ).LFunction := prime_spectrum_eq_lem_22 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_10942 : abelianHeightsDef_422 W ∣ M := core_arithmetic_eq_lem_21106 W M f _ hΔ hE hW.2.2.2.2
  have val_fld_5822 : 1 ≤ abelianHeightsDef_422 W := Nat.pos_of_dvd_of_pos h_le_hyp_10528 hN1
  exact ⟨L, M, f, c, D, hW, h_step_hyp_29554.trans (mul_dvd_mul_left 1728 h_le_hyp_10528),
    h_step_hyp_44056.trans (mul_dvd_mul_left 1728 h_step_hyp_10942), hc, hP, hD,
    h_prod_le_hyp_10.trans (matrix_linear_le_lem_1610 hε hε' hK val_fld_5822 (Nat.le_of_dvd hN1 h_le_hyp_10528))⟩
end Corollaries
