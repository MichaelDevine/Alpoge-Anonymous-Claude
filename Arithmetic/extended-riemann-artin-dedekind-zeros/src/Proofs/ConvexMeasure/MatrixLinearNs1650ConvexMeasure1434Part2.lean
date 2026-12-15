module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1822Part2
import Proofs.ConvexMeasure.MatrixLinearNs1650FlatSumIntegralEqPart2

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370 CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

private theorem convex_measure_prop_lem_1434 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {c : ℝ≥0}
    (h : y.schemes_curves_eq_lem_2 = gaussianReal 0 c) : PolynomialRingsNs74 y := by
  have sq : norm_integral_eq_of_measurable_lem y ^ 2 = c := by
    rw [FilteredRingGrading.integral_eq_lem_364, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [PolynomialRingsNs74, h, sq, Real.toNNReal_coe]

theorem convex_measure_eq_of_zmod_lem_282 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) :
    PolynomialRingsNs74 (core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) := by
  set y := core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)
  have : IsProbabilityMeasure y.schemes_curves_eq_lem_2 :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((FilteredRingGrading.convex_measure_eq_lem_3834 y).trans W.mass)⟩
  refine convex_measure_prop_lem_1434 (convex_measure_eq_of_integrable_integral_lem_4 (c := ⟨∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.convex_measure_prop_lem_1822 hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact sum_integral_eq_lem_8 D hγ hE hp h

end PlacedTensorLiouville.MatrixLinearNs1650
