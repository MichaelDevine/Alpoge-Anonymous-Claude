module

public import Proofs.AbelianHeights.CorollariesSizeRoot
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart122

@[expose] public section

namespace Corollaries

open Real

private lemma core_arithmetic_lt_lem_252 : Nat.log 2 abelianHeightsDef_50 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [abelianHeightsDef_50]

private lemma core_arithmetic_le_lem_210 : abelianHeightsDef_590 = 178560 := by
  rw [abelianHeightsDef_590, abelianHeightsDef_258, core_arithmetic_lt_lem_252]

private lemma core_arithmetic_eq_lem_8472 {C : ℕ} (hC : C ≤ 200000) (h : IsAbelianHeightsExistsPred198 C) : IsAbelianHeightsExistsPred98 := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have diff_on_diff_exists_lem_8 : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' diff_on_diff_exists_lem_8

theorem core_arithmetic_eq_lem_19868 : IsAbelianHeightsExistsPred98 :=
  core_arithmetic_eq_lem_8472 (by rw [core_arithmetic_le_lem_210]; norm_num) core_arithmetic_eq_lem_13236

end Corollaries
