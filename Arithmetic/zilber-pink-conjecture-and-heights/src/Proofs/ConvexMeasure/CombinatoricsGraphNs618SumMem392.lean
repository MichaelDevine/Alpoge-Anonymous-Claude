module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem sum_mem_lem_392 (hW : IsConvexMeasureIffPred8) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) :
    matrixMatrixDef_4 p n b C = matrixMatrixDef_4 p n b (IsSumLtPred20 n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * matrixMatrixDef_4 p n b (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold matrixMatrixDef_4
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, h_step_hyp_60686⟩ := GeneralPosition.convex_measure_le_of_measurable_lem_2 h_step_hyp_47430 hb j
  obtain ⟨hP, hPb⟩ := GeneralPosition.convex_measure_le_of_measurable_lem_2 h_step_hyp_47430 hφ j
  have e := GeneralPosition.sum_mem_of_measurable_lem_2 (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => matrixLinearDef_1294 n U A C q.1 q.2) hH h_step_hyp_60686 hP hPb
    (g := fun q => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)) j))
    (fun q _ => (GeneralPosition.convex_measure_le_of_measurable_lem_2 h_step_hyp_47430 (convex_measure_prop_of_measurable_lem_56 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (GeneralPosition.convex_measure_le_of_measurable_lem_2 h_step_hyp_47430 (convex_measure_prop_of_measurable_lem_56 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSumLtPred20 n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, matrixLinearDef_1294 n U A C q.1 q.2 • AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [Set.indicator_of_mem hμ]
      rw [← convex_measure_eq_of_disjoint_lem_50 hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold IsMeasurableCardSumEqZeroPred sumDef_426
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [IsPrimeZmodLtPred4]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end AnalyticZeroFree.Cone.ConvexMeasureNs794
