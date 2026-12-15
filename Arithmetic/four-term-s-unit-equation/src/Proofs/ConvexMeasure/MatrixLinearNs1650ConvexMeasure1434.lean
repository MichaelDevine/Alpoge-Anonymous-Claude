module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1822
import Proofs.ConvexMeasure.MatrixLinearNs1650FlatSumIntegralEq

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370 CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

private theorem convex_measure_prop_lem_1434 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {c : ℝ≥0} (h : y.schemes_curves_eq_lem_2 = gaussianReal 0 c) :
    PolynomialRingsNs74 y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [PolynomialRingsNs74, FilteredRingGrading.integral_eq_lem_364, h, var, Real.toNNReal_coe]

theorem convex_measure_eq_of_zmod_lem_282 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) :
    PolynomialRingsNs74 (core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) := by
  have normDef_24 : IsProbabilityMeasure (D.zmodDef_96 γ E).schemes_curves_eq_lem_2 :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((FilteredRingGrading.convex_measure_eq_lem_3834 _).trans W.mass)⟩
  exact convex_measure_prop_lem_1434 (y := D.zmodDef_96 γ E) (convex_measure_eq_of_integrable_integral_lem_4
    (c := ⟨∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((FilteredRingGrading.measurable_prod_mem_lem _).integrable one_le_two) fun _ _ _ h => sum_integral_eq_lem_8 D hγ hE hp h)

end PlacedTensorLiouville.MatrixLinearNs1650
