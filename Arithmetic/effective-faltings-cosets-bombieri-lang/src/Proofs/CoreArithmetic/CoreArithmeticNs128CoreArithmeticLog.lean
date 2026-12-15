import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmetic1198
import Proofs.CoreArithmetic.CoreArithmeticNs3278MatrixLinearEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs128
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666 E E.CoreArithmeticNs3278 E.CoreArithmeticNs4020

theorem core_arithmetic_prop_of_log_lem_36 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t) (matrix_eq_zero_lem_168 : t ^ coreArithmeticDef_2832 n ≤ J)
    (diff_on_diff_exists_lem_8 : Real.log J ≤ t) : ContainsSpecialLinear n (coreArithmeticDef_2600 n) (coreArithmeticDef_2600 n * coreArithmeticDef_388 n) 2000 J t := by
  have m0 : (0 : ℝ) ≤ coreArithmeticDef_1512 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ coreArithmeticDef_1512 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have log_sum_prod_exists_lem : 2000 ≤ coreArithmeticDef_1512 2000 n := le_max_right _ _
  have convexMeasureDef_696 : (coreArithmeticDef_1512 2000 n : ℝ) + 1 ≤ ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have tensorPower : ∀ k ≤ coreArithmeticDef_2832 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168
  have matrix_linear_eq_of_matrix_lem_1076 : t ≤ J := by simpa using tensorPower 1 (by unfold coreArithmeticDef_2832; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (coreArithmeticDef_2600 n * coreArithmeticDef_388 n) ≤ J := tensorPower _ (by unfold coreArithmeticDef_2832; omega)
  have CoreArithmeticNs3552 : ((coreArithmeticDef_2600 n * coreArithmeticDef_388 n : ℕ) : ℝ) ≤ t :=
    calc ((coreArithmeticDef_2600 n * coreArithmeticDef_388 n : ℕ) : ℝ) ≤ (coreArithmeticDef_2600 n * coreArithmeticDef_388 n : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (coreArithmeticDef_2600 n * coreArithmeticDef_388 n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diff_on_diff_exists_lem_8
  exact ⟨diff_on_diff_exists_lem_8, by linarith, by unfold coreArithmeticDef_2600; omega, ⟨CoreArithmeticNs3552, by linarith, by nlinarith⟩, hC,
    tensorPower _ (by unfold coreArithmeticDef_2832; omega)⟩

theorem coreArithmeticDef_2498 : IsCoreArithmeticEqPred1928 := by
  intro hL A d hc n J t 𝔖 hn hT matrix_eq_zero_lem_168 diff_on_diff_exists_lem_8 h𝔖 card
  have hB := core_arithmetic_prop_of_log_lem_36 hT matrix_eq_zero_lem_168 diff_on_diff_exists_lem_8
  have h_le_hyp_6700 : (20 : ℝ) ≤ t := by linarith [hB.prop_fld_270.2.1, Nat.cast_nonneg (α := ℝ) n]
  have tensorPower : ∀ k ≤ coreArithmeticDef_2832 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168
  have lifts := hL d hc n J t hn hT hB.prop_fld_1246 diff_on_diff_exists_lem_8
  have small : 3 * CoreArithmeticNs3278.IsConvexMeasureLePred t < 1 - 1 / 2 := by
    have : CoreArithmeticNs3278.IsConvexMeasureLePred t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_le_hyp_6700) 2
    linarith
  obtain ⟨ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ := convex_measure_prop_lem_702 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.prop_fld_530])
    (by linarith) small (tensorPower _ (by unfold coreArithmeticDef_2832; omega)) (by linarith [hB.combinatorics_graph_le_lem_480]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_1400 (Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_2016 Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_584)
    (CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_3208 CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_6386) (CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_eq_lem_21148 Arithmetic2.E.CombinatoricsGraphNs232.core_arithmetic_eq_lem_19162)
    CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_le_lem_4366 CoreArithmeticNs3278.CombinatoricsGraphNs232.CoreArithmeticNs2294.core_arithmetic_eq_lem_2790
    ⟨coreArithmeticDef_2600 n, coreArithmeticDef_2600 n * coreArithmeticDef_388 n, 2000, J, t, hc, hB, ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end Arithmetic2.CoreArithmeticNs128
