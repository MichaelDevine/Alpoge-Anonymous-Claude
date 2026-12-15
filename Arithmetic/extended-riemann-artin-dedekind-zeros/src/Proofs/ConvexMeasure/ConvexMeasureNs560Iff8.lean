module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

def val_iff_lem_8 (ι : ℕ ↪ ℕ) (r : ℕ) : towerBound → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0) ω

def IsConvexMeasureExistsPred2 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : Node2) : W.M.F :=
  IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
