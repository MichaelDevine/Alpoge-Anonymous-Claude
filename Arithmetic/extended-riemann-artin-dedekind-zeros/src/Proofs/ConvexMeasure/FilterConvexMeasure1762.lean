module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs638ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs638ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_1762 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : ConvexMeasureNs1988 w Γ)
    (v₁ : ConvexMeasureNs1988 w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ h_eq_hyp_66 : ℝ} (h₁ : Le act u (ConvexMeasureNs1988.coreArithmeticDef_2316 K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 1 v) ≤ δ₃)
    (h₄ : ∀ X : towerBound → Γ, MatrixLinearNs1134 X → tensorLiouvilleDef_126 (u.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) - h_eq_hyp_66 ≤ tensorLiouvilleDef_126 (u.Y X) (v.Y X)) :
    Le act u (ConvexMeasureNs1988.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * h_eq_hyp_66 + 2 * K * δ₃ * PolynomialRingsNs52.coreArithmeticDef_414 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := PolynomialRingsNs52.core_arithmetic_le_lem_86 (PolynomialRingsNs52.convex_measure_eq_lem_1682 h₂ K) h₁
  have hC := PolynomialRingsNs52.convex_measure_prop_lem_1688 hA K
  have hR := PolynomialRingsNs52.convex_measure_prop_lem_1752 hC (ConvexMeasureNs638.convex_measure_prop_lem_568 v₁ K)
  have hL := PolynomialRingsNs52.convex_measure_prop_lem_472 hR (ConvexMeasureNs638.convex_measure_prop_lem_1306 u v K h₃ h₄)
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hL (le_of_eq (by ring))

end ArtinDedekindLSeries.Filter
