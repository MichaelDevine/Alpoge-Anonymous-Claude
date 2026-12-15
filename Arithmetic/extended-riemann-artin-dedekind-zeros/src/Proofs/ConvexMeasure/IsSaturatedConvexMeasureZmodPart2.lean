module

public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2
import Proofs.ConvexMeasure.ConvexMeasureConeNs4ConeConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_zmod_lem_86 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b α))
    {K : ℝ≥0} (h_step_hyp_50392 : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b α i μ ≤ K) {h : (towerBound → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : IsConvexMeasureLePred118 δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b) h) (hl₂ : IsConvexMeasureLePred118 δ h fun E => K • IsMvpolyPolyIdealEqZeroPred12 W E)
    (h₀ : ∀ E : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (h E)) ≤ δ)
    {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) (h E) ^ 2 ≤
      K * (tensorLiouvilleDef_126 (h E) (IsMvpolyPolyIdealEqZeroPred12 W E) - tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) (IsMvpolyPolyIdealEqZeroPred12 W E)) +
        10 * δ * (K * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) + norm_integral_eq_of_measurable_lem (h E) + norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) + δ) := by
  have hfix : ConvexMeasureConeNs2 E (h E) := fun g hg => by rw [hh g E hE, hg]
  have h_le_hyp_4390 : norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) ^ 2 - δ * norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) ≤
      tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) (h E) :=
    convex_measure_le_lem_2224 (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hb) (AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S hb fun α μ hμ => h_step_hyp_50392 α 0 μ hμ) hE.1
      (f := id) hE hfix ((convex_measure_iff_lem_148.mp hl₁) E hE)
  have hUp := ConvexMeasureConeNs4.convex_measure_prop_of_zmod_lem_284 S hW hb h_step_hyp_50392 hh hδ hl₁ hl₂ h₀ hE
  have h1 := convex_measure_eq_zero_lem_728 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E)
  have h2 := convex_measure_eq_zero_lem_728 (h E)
  have h3 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [CoreArithmeticNs3666.abs_le_lem_16]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ArtinDedekindLSeries.IsSaturated
