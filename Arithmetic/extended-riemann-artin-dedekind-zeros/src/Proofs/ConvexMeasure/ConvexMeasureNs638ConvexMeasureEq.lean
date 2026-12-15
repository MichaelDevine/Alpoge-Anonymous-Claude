module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs638

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_eq_lem_2294 {Γ : Type} (X : towerBound → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    absDef_484 X (K • z) = K • absDef_484 X z := by
  have hc := closed_abs_eq_lem_2 (X := w.A.M.F) X
  have hp := convex_measure_le_of_closed_lem hc.1 hc.2 z
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [convex_measure_eq_lem_6884, convex_measure_le_lem_1476, show absDef_484 X z = CoreArithmeticNs176.proj {y | ConvexMeasureConeNs2 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem convex_measure_eq_lem_6554 {Γ : Type} [Fintype Γ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {v : w.A.M.F}
    (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 X v) (K : ℝ≥0) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v) = K • core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 v := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have h_step_hyp_18030 : ConvexMeasureConeNs2 X (K • v) := (closed_abs_eq_lem_2 X).1.smul K _ core_arithmetic_eq_lem_15176
  rw [abs_le_lem_1736 hB h_step_hyp_18030 K, abs_le_lem_1736 hB core_arithmetic_eq_lem_15176 1, one_smul, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_2294]

private theorem convex_measure_eq_lem_640 {Γ : Type} [Fintype Γ] {X : towerBound → Γ} {B : WittSubspaceNs122} (hB : B.Is X) {u : w.A.M.F}
    (hu : ConvexMeasureConeNs2 X u) : tensorLiouvilleDef_126 u (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = -tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
  have hk := WittSubspaceNs122.convex_measure_eq_lem_4804 (W := w.A.toConvexMeasureNs210) (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB hu)
  have h := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B) u).1 hk
  rw [WittSubspaceNs122.Is.top hB] at h
  linarith

theorem convex_measure_prop_lem_1306 {Γ : Type} [Fintype Γ] (u v : ConvexMeasureNs1988 w Γ) (K : ℝ≥0) {δ₃ h_eq_hyp_66 : ℝ}
    (h₃ : PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 1 v) ≤ δ₃)
    (h₄ : ∀ X : towerBound → Γ, MatrixLinearNs1134 X → tensorLiouvilleDef_126 (u.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) - h_eq_hyp_66 ≤ tensorLiouvilleDef_126 (u.Y X) (v.Y X)) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 K (PolynomialRingsNs52.add (v.smul K) u)) u
      (√(2 * K * h_eq_hyp_66 + 2 * K * δ₃ * PolynomialRingsNs52.coreArithmeticDef_414 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hu : ConvexMeasureConeNs2 X (u.Y X) := u.fix X hX
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 X (v.Y X) := v.fix X hX
  have h_step_hyp_18030 : ConvexMeasureConeNs2 X (K • v.Y X) := (closed_abs_eq_lem_2 X).1.smul K _ core_arithmetic_eq_lem_15176
  have hy : ConvexMeasureConeNs2 X (K • v.Y X ⊞₂ u.Y X) := (closed_abs_eq_lem_2 X).1.box _ h_step_hyp_18030 _ hu
  show dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v.Y X ⊞₂ u.Y X)
  have h_eq_hyp_2426 : PolynomialRingsNs52.coreArithmeticDef_414 u = norm_integral_eq_of_measurable_lem (u.Y X) := PolynomialRingsNs52.matrix_linear_exists_lem_1344 u X hX
  have hn1 : PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 1 v) = norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (v.Y X)) :=
    PolynomialRingsNs52.matrix_linear_exists_lem_1344 (PolynomialRingsNs52.card_prop_lem_8 1 v) X hX
  have hd : dist c (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v.Y X)) ≤ norm_integral_eq_of_measurable_lem (u.Y X) := by
    refine (convex_measure_le_lem_2350 (hy.convex_measure_eq_lem_7594 hX.1) (h_step_hyp_18030.convex_measure_eq_lem_7594 hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, convex_measure_le_lem_3588]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have h_ne_zero_hyp_1976 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v.Y X)) ≤ K * δ₃ := by
    rw [convex_measure_eq_lem_6554 hX core_arithmetic_eq_lem_15176 K, convex_measure_eq_lem_6884]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, norm_integral_eq_of_measurable_lem x = dist 0 x := fun x => by
      rw [← convex_measure_le_lem_3588 (0 : w.A.M.F) x, convex_measure_eq_lem_2438]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v.Y X)) c
    rw [dist_comm (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 K (K • v.Y X)) c] at this
    linarith
  have hip : norm_integral_eq_of_measurable_lem (u.Y X) ^ 2 - K * h_eq_hyp_66 ≤ tensorLiouvilleDef_126 c (u.Y X) := by
    have h1 := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (X := w.A.M.F) X).1 (closed_abs_eq_lem_2 X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)).2.2.1 _ hu
    have hce : c = absDef_484 X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := abs_le_lem_1736 hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [convex_measure_eq_lem_500]
    have h2 := convex_measure_le_lem_3684 (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
    have h3 := convex_measure_le_lem_3684 (u.Y X) (K • v.Y X) (u.Y X)
    rw [convex_measure_eq_lem_5064] at h2 h3
    rw [convex_measure_eq_zero_lem_266] at h3
    rw [convex_measure_eq_lem_640 hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have h_step_hyp_60284 : 0 ≤ norm_integral_eq_of_measurable_lem c := convex_measure_eq_zero_lem_728 c
  have hsq : norm_integral_eq_of_measurable_lem c ^ 2 ≤ (norm_integral_eq_of_measurable_lem (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ h_step_hyp_60284 hnc 2
  have hds := abs_le_lem_16 c (u.Y X)
  have h_eq_hyp_1326 : dist c (u.Y X) ^ 2 ≤
      2 * K * h_eq_hyp_66 + 2 * K * δ₃ * PolynomialRingsNs52.coreArithmeticDef_414 u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, h_eq_hyp_2426]
    nlinarith
  exact Real.le_sqrt_of_sq_le h_eq_hyp_1326

end ArtinDedekindLSeries.Filter.ConvexMeasureNs638
