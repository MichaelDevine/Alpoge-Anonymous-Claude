module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.WittSubspaceNs42

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable (A : MatrixLinearNs110) {Γ Δ Θ : Type}

theorem convex_measure_le_lem_3420 {U : towerBound → Γ} {V : towerBound → Δ} {Z : towerBound → Θ} (hU : Loc U) (hV : Loc V) (IsConvexMeasureExistsPred82 : Loc Z)
    (hUV : Indep U V) (h_step_hyp_51548 : Indep (mvpoly_poly_eq_lem_28 Z U) V) {a x : A.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0) (hxm : x.integrable_integral_eq_of_tendsto_lem = 0) (hx : ConvexMeasureConeNs2 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (matrix_linear_eq_zero_lem_1192 : 0 ≤ e') (h_le_hyp_1604 : H U ≤ T) (val_fld_5230 : H V ≤ T)
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) ≤ e) (h_step_hyp_18170 : tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) ≤ e')
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 ≤ tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) + e') :
    tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_le_lem_3420 A.toConvexMeasureNs210 hU hV IsConvexMeasureExistsPred82 hUV h_step_hyp_51548 ha (convex_measure_eq_lem_3976 hxm) hx hΛ matrix_linear_eq_zero_lem_1192 h_le_hyp_1604 val_fld_5230 hd h_step_hyp_18170 polynomial_rings_le_of_mvpoly_poly_lem_152

theorem sqrt_abs_le_lem_6 {c : towerBound → Δ} {Z : towerBound → Θ} (hc : Loc c) (IsConvexMeasureExistsPred82 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (hfix : ConvexMeasureConeNs2 Z x') {e e' T : ℝ}
    (h_ne_zero_hyp_124 : H c ≤ T) (hna : norm_integral_eq_of_measurable_lem a ≤ 2 * Real.sqrt T) (hnx : norm_integral_eq_of_measurable_lem x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) ≤ e) (hn : |norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem x' ^ 2| ≤ e') :
    |tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact ArtinDedekindLSeries.PolynomialRingsNs50.sqrt_abs_le_lem_6 A.toConvexMeasureNs210 hc IsConvexMeasureExistsPred82 hZc ha hx' (convex_measure_eq_lem_3976 hx') hfix h_ne_zero_hyp_124 hna hnx hd hn

theorem convex_measure_le_of_sqrt_abs_lem {c : towerBound → Δ} {Z : towerBound → Θ} (hc : Loc c) (IsConvexMeasureExistsPred82 : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (hfix : ConvexMeasureConeNs2 Z x') {e e' T : ℝ}
    (h_ne_zero_hyp_124 : H c ≤ T) (hna : norm_integral_eq_of_measurable_lem a ≤ 2 * Real.sqrt T) (hnx : norm_integral_eq_of_measurable_lem x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) ≤ e) (hn : |norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_le_of_sqrt_abs_lem A.toConvexMeasureNs210 hc IsConvexMeasureExistsPred82 hZc ha hx' (convex_measure_eq_lem_3976 hx') hfix h_ne_zero_hyp_124 hna hnx hd hn hρ

theorem convex_measure_eq_lem_3472 {X : towerBound → Γ} {c : towerBound → Δ} (hX : Loc X) (hc : Loc c) (h_card_eq_hyp_30 : Indep X c)
    {x x' : A.M.F} (hxm : x.integrable_integral_eq_of_tendsto_lem = 0) (h_ideal_mem_hyp_8 : x'.integrable_integral_eq_of_tendsto_lem = 0) (hx : ConvexMeasureConeNs2 X x) (hx' : ConvexMeasureConeNs2 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) = dist x x' := by
  exact ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_eq_lem_3472 A.toConvexMeasureNs210 hX hc h_card_eq_hyp_30 (convex_measure_eq_lem_3976 hxm) (convex_measure_eq_lem_3976 h_ideal_mem_hyp_8)
    (convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hxm, h_ideal_mem_hyp_8, add_zero])) hx hx' ρ

theorem convex_measure_eq_lem_3932 {X : towerBound → Γ} {c : towerBound → Δ} (hX : Loc X) (hc : Loc c) (h_card_eq_hyp_30 : Indep X c)
    {x : A.M.F} (hxm : x.integrable_integral_eq_of_tendsto_lem = 0) (hx : ConvexMeasureConeNs2 X x) (ρ : ℝ≥0) :
    absDef_484 X (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) = x := by
  exact ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_eq_lem_3932 A.toConvexMeasureNs210 hX hc h_card_eq_hyp_30 (convex_measure_eq_lem_3976 hxm) hx ρ

end ArtinDedekindLSeries.PolynomialRingsNs50.WittSubspaceNs42
