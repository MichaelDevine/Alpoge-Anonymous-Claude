import Proofs.WittSubspace.CoreArithmeticNs2430Sum164Part2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

def CombinatoricsGraphNs272 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred2 ξ κ → IsMatrixInjZmodEqPred ξ κ

def CombinatoricsGraphNs920 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred4 ξ κ → IsMatrixInjZmodEqPred2 ξ κ

def WittSubspaceNs594 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a b : σ × Fin n → ℝ≥0), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    MatrixZmodStruct2 ξ κ Z w top bot N s a b (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) (ξ Z w b))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
