import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic850Part2
import Proofs.CoreArithmetic.ExplicitBoundsPrimeSumNe
import Proofs.CombinatoricsGraph.ExplicitBoundsCombinatoricsGraphLe
import Proofs.CoreArithmetic.CoreArithmeticNs2294CoreArithmeticLePart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphEqPart4
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart5
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart6
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart4

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666 E E.CoreArithmeticNs3278 E.CoreArithmeticNs3914

theorem core_arithmetic_prop_of_log_lem_16 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1) ^ 3 ≤ t) (matrix_eq_zero_lem_168 : t ^ (coreArithmeticDef_50 n * 530) ≤ J)
    (diff_on_diff_exists_lem_8 : Real.log J ≤ t) : ExplicitBounds.LogStruct44 n (coreArithmeticDef_50 n) (coreArithmeticDef_50 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds.coreArithmeticDef_2508 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ ExplicitBounds.coreArithmeticDef_2508 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have log_sum_prod_exists_lem : 2000 ≤ ExplicitBounds.coreArithmeticDef_2508 2000 n := le_max_right _ _
  have convexMeasureDef_696 : (ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1 ≤ ((ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have tensorPower : ∀ k ≤ coreArithmeticDef_50 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168
  have matrix_linear_eq_of_matrix_lem_1076 : t ≤ J := by simpa using tensorPower 1 (by unfold coreArithmeticDef_50; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (coreArithmeticDef_50 n * 530) ≤ J := matrix_eq_zero_lem_168
  have CoreArithmeticNs3552 : ((coreArithmeticDef_50 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((coreArithmeticDef_50 n * 530 : ℕ) : ℝ) ≤ (coreArithmeticDef_50 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (coreArithmeticDef_50 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diff_on_diff_exists_lem_8
  exact ⟨diff_on_diff_exists_lem_8, by linarith, by unfold coreArithmeticDef_50; omega, ⟨CoreArithmeticNs3552, by linarith, by nlinarith⟩, hC,
    tensorPower _ (by unfold coreArithmeticDef_50; omega)⟩

theorem log_le_lem_1422 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1) ^ 3 ≤ t) (matrix_eq_zero_lem_168 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds.coreArithmeticDef_2508 2000 n := Nat.cast_nonneg _
  have convexMeasureDef_696 : (1 : ℝ) ≤ ((ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have convexMeasureDef_642 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans matrix_eq_zero_lem_168)
  have tensorPower : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem core_arithmetic_eq_lem_5848 : IsCoreArithmeticEqPred1238 := by
  intro hL A d hc n J t 𝔖 hn hT matrix_eq_zero_lem_168 h_lin_indep_not_hyp h𝔖 card
  have hB := core_arithmetic_prop_of_log_lem_16 hT matrix_eq_zero_lem_168 (log_le_lem_1422 hn hT matrix_eq_zero_lem_168 h_lin_indep_not_hyp)
  have h_le_hyp_6700 : (20 : ℝ) ≤ t := by linarith [hB.prop_fld_2310.2.1, Nat.cast_nonneg (α := ℝ) n]
  have tensorPower : ∀ k ≤ coreArithmeticDef_50 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168
  have lifts := hL d hc n J t hn hT hB.prop_fld_2342 h_lin_indep_not_hyp
  have small : 3 * CoreArithmeticNs3278.IsConvexMeasureLePred t < 1 - 1 / 2 := by
    have : CoreArithmeticNs3278.IsConvexMeasureLePred t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_le_hyp_6700) 2
    linarith
  obtain ⟨ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ := convex_measure_prop_lem_702 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.prop_fld_910])
    (by linarith) small (tensorPower _ (by unfold coreArithmeticDef_50; omega)) (by linarith [hB.prop_fld_718]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_1400 (ExplicitBounds.combinatorics_graph_le_lem_80 ExplicitBounds.combinatorics_graph_le_lem_274)
    (CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_3208 CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_6386) (CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_eq_lem_21148 ExplicitBounds.core_arithmetic_eq_lem_21604)
    CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_le_lem_4366 CoreArithmeticNs3278.CombinatoricsGraphNs232.CoreArithmeticNs2294.core_arithmetic_eq_lem_2790
    ⟨coreArithmeticDef_50 n, coreArithmeticDef_50 n * 530, 2000, J, t, hc, hB, ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end Arithmetic2.EffectiveAbcEngine
