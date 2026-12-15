module
public import Proofs.AbelianHeights.CorollariesSizeRoot
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart127
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart56
public import Proofs.CoreArithmetic.CorollariesCoeffEq926
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart7
public import Proofs.MatrixLinear.CorollariesMatrixLinearNePart4
public import Proofs.ConvexMeasure.CorollariesNormLeAnalytic
public import Proofs.CombinatoricsGraph.CorollariesCoeffEq84

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma core_arithmetic_lt_lem_252 : Nat.log 2 abelianHeightsDef_50 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [abelianHeightsDef_50]

private lemma core_arithmetic_eq_lem_19830 : abelianHeightsDef_258 abelianHeightsDef_50 = 186 := by
  rw [abelianHeightsDef_258, core_arithmetic_lt_lem_252]

theorem core_arithmetic_le_lem_196 : IsInjAbsLePred := by
  have hC : 1 ≤ abelianHeightsDef_50 := by norm_num [abelianHeightsDef_50]
  have h_step_hyp_30600 : IsInjAbsLePred2 (abelianHeightsDef_258 abelianHeightsDef_50) :=
    core_arithmetic_eq_lem_6858 abelianHeightsDef_50 hC convex_measure_eq_lem_7704 combinatorics_graph_eq_lem_734
      coeff_eq_lem_926 core_arithmetic_eq_lem_12980 abs_sum_ne_zero_lem_8 core_arithmetic_eq_lem_17186
  intro M w hM hw hinv m γ hγ
  have h := h_step_hyp_30600 M w hM hw hinv m γ hγ
  rw [core_arithmetic_eq_lem_19830] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have diff_on_diff_exists_lem_8 : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) diff_on_diff_exists_lem_8
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end Corollaries
