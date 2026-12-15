module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeLe20
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ConvexMeasure.ConvexMeasureNs852ConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart20
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart29
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart31
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.WittSubspaceNs8 AnalyticZeroFree.ConvexMeasureNs1386

theorem CoreArithmeticNs2422.convex_measure_eq_lem_1076 (g : CoreArithmeticNs2422) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.absDef_114 i → μ ∈ g.absDef_114 j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem CoreArithmeticNs2422.convex_measure_le_lem_916 (g : CoreArithmeticNs2422) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.val_fld_6058.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp h0)
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem CoreArithmeticNs2422.exp_le_lem_540 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.absDef_114 i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.val_fld_5168.le
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace TowerConstants
variable {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L)

theorem convex_measure_exists_lem_456 (j d : ℕ) (μ : ℝ) : t.IsSumLtPred4 j d μ ≤ 1 := by
  unfold TowerConstants.IsSumLtPred4
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, h_step_hyp_31552⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, h_step_hyp_31552]
      · exact zero_le_one
    · intro b _ coeff_ne_zero_of_val_lem
      have hb : μ ∉ g.absDef_114 b := fun h => coeff_ne_zero_of_val_lem (g.convex_measure_eq_lem_1076 h h_step_hyp_31552)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem convex_measure_le_lem_3362 (i : ℕ) : t.card_le_lem_910 i ≤ t.n := by
  unfold TowerConstants.card_le_lem_910 TowerConstants.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem convex_measure_lt_lem_170 (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : ConvexMeasureNs1910 n (t.IsSumLtPred4 j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.convex_measure_exists_lem_456 j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold TowerConstants.IsSumLtPred4
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.card_le_lem_910 i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold TowerConstants.IsSumLtPred4
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.card_le_lem_910 i
    · have h2 : d < t.card_le_lem_910 i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [TowerConstants.IsSumLtPred4, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.card_le_lem_910 i := by have := t.convex_measure_le_lem_3362 i; omega
    simp [this]

end TowerConstants

theorem convex_measure_le_lem_4056 {m : ℕ} (hm : 4 ≤ m) : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by
  unfold convexMeasureDef_900 convexMeasureDef_534
  omega

theorem convex_measure_eq_zero_lem_944 {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : logSumDef_16 m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact convex_measure_eq_zero_lem_114 h_deriv_hyp_20 hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr h_deriv_hyp_20)
    have hw : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by exact_mod_cast convex_measure_le_lem_4056 hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have h_le_hyp_3382 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h_step_hyp_27402 : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := convex_measure_eq_zero_lem_76 hμ0 h_step_hyp_27402
    have h1 := convex_measure_le_lem_398 m k h_deriv_hyp_20 hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (convex_measure_le_lem_3060 m k wd r μ i)

theorem convex_measure_eq_lem_7472 {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    ConvexMeasureNs1910 (2 * m) fun i μ => (absDef_2 A a (logSumDef_16 m k wd r μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal := by
  have h_step_hyp_61992 : 0 < logDef_4 (convexMeasureDef_534 m) := ConvexMeasureNs852.convex_measure_lt_lem_278 (by unfold convexMeasureDef_534; omega)
  apply convex_measure_eq_of_measurable_lem_124 (g := fun μ i => absDef_2 A a (logSumDef_16 m k wd r μ i / logDef_4 (convexMeasureDef_534 m))) (C := 1)
  · intro i
    exact measurable_eq_lem_180 A a ((cont_eq_of_measurable_lem m k wd r i).div_const _)
  · intro i μ
    exact convex_measure_eq_zero_lem_540 A a _
  · intro μ i
    have h := measurable_eq_lem_80 m k wd r μ (Nat.le_succ i)
    have h' : logSumDef_16 m k wd r μ (i + 1) / logDef_4 (convexMeasureDef_534 m) ≤
        logSumDef_16 m k wd r μ i / logDef_4 (convexMeasureDef_534 m) := div_le_div_of_nonneg_right h h_step_hyp_61992.le
    unfold absDef_2
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [convex_measure_eq_zero_lem_944 (by omega) h_deriv_hyp_20 hr hk hi, zero_div, convex_measure_eq_zero_lem_556]

theorem convex_measure_eq_of_measurable_lem_118 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ConvexMeasureNs1910 1 (convexMeasureDef_644 fun μ => (absDef_2 A α (φ μ)).toNNReal) :=
  convex_measure_prop_of_measurable_lem_30 (measurable_eq_lem_180 A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using convex_measure_eq_zero_lem_540 A α (φ μ)⟩

section ConvexMeasureNs1152
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end ConvexMeasureNs1152

end AnalyticZeroFree
