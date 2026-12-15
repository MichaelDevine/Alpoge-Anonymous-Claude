module

public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1888

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176

variable (A : MatrixLinearNs110) {Γ Δ : Type}

theorem convex_measure_le_lem_420 {U : towerBound → Γ} {V : towerBound → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) ^ 2 ≤
      2 * tensorLiouvilleDef_126 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) - 2 * tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have h_step_hyp_54394 : Loc (mvpoly_poly_eq_lem_28 U V) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) hUV
  have h_mem_hyp_3346 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) ^ 2 = H U + H V := by
    rw [hP, convex_measure_le_lem_3988, convex_measure_eq_lem_5852 hU, convex_measure_eq_lem_5852 hV, hP0]; ring
  have h_eq_hyp_6392 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) = H U := by
    rw [convex_measure_eq_lem_500]; exact convex_measure_eq_lem_470 h_step_hyp_54394 (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_10226 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) = H V := by
    rw [convex_measure_eq_lem_500]; exact convex_measure_eq_lem_470 h_step_hyp_54394 (inj_eq_lem_156 _ _)
  have e1 := abs_le_lem_16 ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V)
    (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  have e2 := convex_measure_le_lem_3988 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V)
  have matrix_linear_eq_lem_9940 := convex_measure_le_lem_3988 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U)
  have matrix_linear_eq_lem_662 := convex_measure_le_lem_3988 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  have core_arithmetic_eq_lem_18972 := convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) hU
  have h_eq_hyp_5750 := convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) hV
  have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V)
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U)
  have core_arithmetic_le_lem_3670 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  have core_arithmetic_le_lem_3792 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  have core_arithmetic_le_lem_5312 := PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_2582 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  have c1 := convex_measure_eq_lem_500 ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  have c2 := convex_measure_eq_lem_500 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) f
  have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U)
  have combinatoricsGraphDef_634 := convex_measure_eq_lem_500 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V)) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V)
  have combinatoricsGraphDef_290 := convex_measure_eq_lem_500 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V)
  have polynomial_rings_prop_lem_1164 := convex_measure_eq_lem_500 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 U)
  have matrix_linear_prop_lem_1382 := convex_measure_eq_lem_500 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 V)
  have matrix_linear_prop_lem_1058 := convex_measure_eq_lem_500 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 U V))
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1888
