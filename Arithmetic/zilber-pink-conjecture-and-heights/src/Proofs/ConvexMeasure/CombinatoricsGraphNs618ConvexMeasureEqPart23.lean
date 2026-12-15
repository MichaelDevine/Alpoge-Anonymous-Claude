module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart18

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

theorem convex_measure_eq_lem_2690 {p : ℕ} (h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (h_le_hyp_12678 : η ≤ 1 / 5) (hl : 2 ≤ l) (combinatorics_graph_ne_zero_lem_98 : 2 * l ≤ p) {h_step_hyp_16430 : ℝ → ℝ≥0}
    (core_arithmetic_eq_lem_23628 : ∀ μ ∈ Set.Ico 1 (p : ℝ), h_step_hyp_16430 μ - MatrixLinearNs370.matrixLinearDef_20 η l = MatrixLinearNs370.IsSuppAbsLePred η l μ) (μ : ℝ) :
    core_arithmetic_prop_lem_2 p h_step_hyp_16430 μ / l.toNNReal - (2 - η / 2).toNNReal = (η * IsConvexMeasureLePred134 η (μ / l)).toNNReal := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : core_arithmetic_prop_lem_2 p h_step_hyp_16430 μ = h_step_hyp_16430 μ := by
      unfold core_arithmetic_prop_lem_2
      rw [h_step_hyp_47430, Set.indicator_of_mem hμ]
    rw [hc]
    have h := core_arithmetic_eq_lem_23628 μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, MatrixLinearNs370.matrixLinearDef_20] at hr
    rw [convex_measure_eq_lem_1258 hη h_ne_zero_hyp_608 μ, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_608.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ h_ne_zero_hyp_608.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (convex_measure_le_lem_3628 hη _))]
    have e : (h_step_hyp_16430 μ : ℝ) / l - (2 - η / 2) = ((h_step_hyp_16430 μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((h_step_hyp_16430 μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((h_step_hyp_16430 μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right h_ne_zero_hyp_608.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : core_arithmetic_prop_lem_2 p h_step_hyp_16430 μ = 0 := by
      unfold core_arithmetic_prop_lem_2
      rw [h_step_hyp_47430, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : IsConvexMeasureLePred134 η (μ / l) = 0 := by
      apply convex_measure_eq_zero_lem_290
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ h_ne_zero_hyp_608]
        nlinarith
      · right
        rw [le_div_iff₀ h_ne_zero_hyp_608]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end AnalyticZeroFree
