import Proofs.CoreArithmetic.CoreArithmeticNs2294CoreArithmeticLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphEq
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart3
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart3
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

theorem matrix_linear_eq_lem_2356 {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ coreArithmeticDef_1440 M n ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) :
    ContainsSpecialLinear n (combinatoricsGraphDef_180 M n) (coreArithmeticDef_1114 M n) c₀ J t ∧ ∀ k ≤ coreArithmeticDef_1440 M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ coreArithmeticDef_1512 M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ coreArithmeticDef_1512 M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have abelian_heights_eq_lem_2914 : (M : ℝ) ≤ coreArithmeticDef_1512 M n := Nat.cast_le.2 (le_max_right _ _)
  have convexMeasureDef_696 : (coreArithmeticDef_1512 M n : ℝ) + 1 ≤ ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ≤ t := by linarith
  have h_le_hyp_6700 : (20 : ℝ) ≤ t := by linarith
  have tensorPower : ∀ k ≤ coreArithmeticDef_1440 M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ coreArithmeticDef_1114 M n ≤ J := tensorPower _ (by unfold coreArithmeticDef_1440; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have CoreArithmeticNs3552 : (coreArithmeticDef_1114 M n : ℝ) ≤ t :=
    calc (coreArithmeticDef_1114 M n : ℝ) ≤ coreArithmeticDef_1114 M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ coreArithmeticDef_1114 M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diff_on_diff_exists_lem_8
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨diff_on_diff_exists_lem_8, h_le_hyp_6700.trans (by simpa using tensorPower 1 (by unfold coreArithmeticDef_1440; omega)), by unfold combinatoricsGraphDef_180; omega,
    ⟨CoreArithmeticNs3552, by linarith, by nlinarith⟩, hC, tensorPower _ (by unfold coreArithmeticDef_1440; omega)⟩, tensorPower⟩

theorem convex_measure_iff_lem_296 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.IsLogLePred30 c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ coreArithmeticDef_1440 M n ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : ConvexMeasureNs412 d n, CombinatoricsGraphNs S (combinatoricsGraphDef_180 M n) J t ∧ ContainsSpecialLinear n (combinatoricsGraphDef_180 M n) (coreArithmeticDef_1114 M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, tensorPower⟩ := matrix_linear_eq_lem_2356 hM hT hK diff_on_diff_exists_lem_8
  have m1 : n ≤ coreArithmeticDef_1512 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have log_sum_prod_exists_lem : 10 ≤ coreArithmeticDef_1512 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have val_fld_1812 : (2 : ℝ) ≤ (coreArithmeticDef_1512 M n : ℝ) := by exact_mod_cast (show 2 ≤ coreArithmeticDef_1512 M n by omega)
  have val_fld_5106 : c₀ ≤ (coreArithmeticDef_1512 M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have h_le_hyp_6700 : (20 : ℝ) ≤ t := by linarith [hB.prop_fld_270.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_of_log_lem_6 d hc (b := combinatoricsGraphDef_180 M n) (c := coreArithmeticDef_1054 n) le_rfl m1 log_sum_prod_exists_lem val_fld_1812 val_fld_5106 le_rfl le_rfl hT
    (tensorPower _ (by unfold coreArithmeticDef_1440; omega)) diff_on_diff_exists_lem_8
  have small : 3 * IsConvexMeasureLePred t < 1 - 1 / 2 := by
    have : IsConvexMeasureLePred t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_le_hyp_6700) 2
    linarith
  obtain ⟨ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ := convex_measure_prop_lem_702 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.prop_fld_530])
    (by linarith) small (tensorPower _ (by unfold coreArithmeticDef_1440; omega)) (by linarith [hB.combinatorics_graph_le_lem_480]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := CombinatoricsGraphNs232.combinatorics_graph_eq_lem_1400 (Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_2016 Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_584)
    (CombinatoricsGraphNs232.combinatorics_graph_eq_lem_3208 CombinatoricsGraphNs232.combinatorics_graph_eq_lem_6386) (CombinatoricsGraphNs232.core_arithmetic_eq_lem_21148 Arithmetic2.E.CombinatoricsGraphNs232.core_arithmetic_eq_lem_19162) CombinatoricsGraphNs232.core_arithmetic_le_lem_4366 CombinatoricsGraphNs232.CoreArithmeticNs2294.core_arithmetic_eq_lem_2790
    ⟨combinatoricsGraphDef_180 M n, coreArithmeticDef_1114 M n, c₀, J, t, hc, hB, ζ, ζ', val_fld_4452, coreArithmeticDef_1396⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end Arithmetic2.E.CoreArithmeticNs3278
