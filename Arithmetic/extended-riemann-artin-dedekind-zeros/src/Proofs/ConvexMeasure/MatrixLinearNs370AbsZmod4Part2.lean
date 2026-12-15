module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefectPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart34

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
def absZmodDef_4 (v : ArtinGaloisStruct14 p) : OnePoint (ZMod p) → ArtinGaloisStruct14 p
  | OnePoint.infty => zmodDef_72 matrixLinearDef_636 v
  | (s : ZMod p) => e p 0 + s • zmodDef_72 matrixLinearDef_636 v
open Classical in
def zmodDef_148 (z : OnePoint (ZMod p) → M.F) : CurveReduction p M :=
  submoduleDef p (Finset.univ.map (linear_recurrence_le_lem p)) fun v => z (Function.invFun (linear_recurrence_le_lem p) v)
def ConvexMeasureNs34.convexMeasureDef_802 (X : ConvexMeasureNs34 a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : ArtinGaloisStruct14 p) : M.F :=
  (zmodDef_148 fun s => X.F (absZmodDef_4 v s)).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ)

end PlacedTensorLiouville.MatrixLinearNs370
