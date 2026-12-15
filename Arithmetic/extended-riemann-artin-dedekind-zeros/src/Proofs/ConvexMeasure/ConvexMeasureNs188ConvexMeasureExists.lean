module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

def Node2.IsConvexMeasureExistsPred2 (p : ℕ) [Fact p.Prime] (v : Node2) : OnePoint (AlgClosureLoc6 p) := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (Node2.IsSubmoduleIffPred p v)

structure ZmodStruct46 (n : ℕ) (U : Set ℝ) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : CurveReduction p W.M) : Prop where
  convex_measure_eq_lem_2858 : η.ConvexMeasureNs310
  fix : ∀ s, ConvexMeasureConeNs2 Z (η.convex_measure_eq_lem_120 s)
  pos : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η
  neg : ∀ B : WittSubspaceNs122, -sumPrimeDef_8 p n (convexMeasureDef_830 c U) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η
  finrank_abs_zmod_eq_lem : norm_integral_eq_of_measurable_lem η ^ 2 = primeSumPrimeDef p n (convexMeasureDef_830 c U) (convexMeasureDef_830 c U)
  con : ∀ y, IsConvexMeasureEqZeroPred4 n y → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
    primeSumPrimeDef p n (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v₀)) (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v₀) η
  fib : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 c U) → η.convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p (some v₀)) = zmodZmodDef_46 S n (convexMeasureDef_830 c U) Z v₀
  dg : ConvexMeasureNs1216 p (convexMeasureDef_830 c U) → η.matrix_linear_le_lem_12 ≤ sumPrimeDef_10 p n (convexMeasureDef_830 c U)
  val_fld_3192 : ConvexMeasureNs1216 p (convexMeasureDef_830 c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * primeSumPrimeDef p n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (x • zmodDef_228 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z) η
  prop_fld_408 : ConvexMeasureNs1216 p (convexMeasureDef_830 c U) → ∀ y, IsConvexMeasureEqZeroPred4 n y → ConvexMeasureNs1216 p (convexMeasureDef_830 y U) → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
    primeSumPrimeDef p n (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (zmodDef_228 S n (convexMeasureDef_830 y U) Z) η
  gen : ConvexMeasureNs1216 p (convexMeasureDef_830 c U) → ∀ y, IsConvexMeasureEqZeroPred4 n y → ConvexMeasureNs1216 p (convexMeasureDef_830 y U) → ∀ v : Node2,
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_830 y U) Z v)) η = primePrimeDef_12 p n (convexMeasureDef_830 y U) (convexMeasureDef_830 c U)
  val_fld_6112 : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U) → ∀ v : Node2, η.convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p v) = IsAbsZmodPropPred8 S n (convexMeasureDef_830 c U) Z v
  val_fld_2860 : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U) → ∀ (v : ℤ) y, IsConvexMeasureEqZeroPred4 n y → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
    primeSumPrimeDef p n (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) η

end ArtinDedekindLSeries.ConvexMeasureNs188
