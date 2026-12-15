module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart2

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ : Type}

private theorem core_arithmetic_eq_zero_lem_222 {B : WittSubspaceNs122} {X : towerBound → Γ} (hB : B.Is X) : IsMvpolyPolyIdealEqZeroPred12 W X ⊞₂ B.mvpoly_poly_eq_lem_14 W = 0 := by
  rw [← WittSubspaceNs122.Is.top (W := W) hB, convex_measure_eq_lem_5090]
  exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B

theorem core_arithmetic_prop_lem_3170 {B : WittSubspaceNs122} {X : towerBound → Γ} (hB : B.Is X) {y : W.M.F} (hy : ConvexMeasureConeNs2 X y) :
    ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) y := by
  have h := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (W := W) (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB hy)
  rwa [WittSubspaceNs122.Is.top (W := W) hB] at h

theorem core_arithmetic_prop_lem_594 {B : WittSubspaceNs122} {X : towerBound → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.MatrixLinearNs2764 W y) :
    ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) y := by
  have h := (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) B)).1 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 hy)
  rwa [WittSubspaceNs122.Is.top (W := W) hB] at h

theorem core_arithmetic_le_lem_3628 {B : WittSubspaceNs122} {X : towerBound → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) α) (hβ : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) β) :
    ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) (α ⊞₂ β) := by
  exact ConvexMeasureNs1122.box (core_arithmetic_eq_zero_lem_222 hB) hα hβ

theorem core_arithmetic_eq_lem_22804 {B : WittSubspaceNs122} {X : towerBound → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) α) (hβ : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) β) (t : ℝ≥0) :
    tensorLiouvilleDef_126 α (β ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W X) = tensorLiouvilleDef_126 α β + t * tensorLiouvilleDef_126 α (IsMvpolyPolyIdealEqZeroPred12 W X) := by
  exact ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 (core_arithmetic_eq_zero_lem_222 hB) hβ hα t

theorem core_arithmetic_eq_lem_11208 {B : WittSubspaceNs122} {X : towerBound → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) α) (hβ : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W X) (B.mvpoly_poly_eq_lem_14 W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W X) (β ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W X) = dist α β := by
  exact ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 (core_arithmetic_eq_zero_lem_222 hB) t) (hα.abs_eq_lem_10 t) (hβ.abs_eq_lem_10 t)

end ArtinDedekindLSeries.IsSaturated
