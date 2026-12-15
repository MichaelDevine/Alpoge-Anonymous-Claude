module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableIntegralLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem convex_measure_le_of_measurable_lem_2 (h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p)) {x : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) (j : ℕ) :
    Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator h_step_hyp_47430, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {E₁ E₂ : towerBound → ZMod (p ^ n)}

end AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition
