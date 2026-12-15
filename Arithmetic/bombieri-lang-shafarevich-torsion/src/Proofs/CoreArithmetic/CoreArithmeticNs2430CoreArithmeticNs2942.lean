import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

def CoreArithmeticNs2942 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    MatrixZmodStruct2 ξ κ Z w top bot N s a b₁ c₁ → MatrixZmodStruct2 ξ κ Z w top bot N s a b₂ c₂ →
    MatrixZmodStruct2 ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def IsCoreArithmeticEqPred586 : Prop := CombinatoricsGraphNs272 → CombinatoricsGraphNs920 → CoreArithmeticNs2942 → WittSubspaceNs594 → WittSubspaceNs462 →
  IsMatrixZmodEqZeroPred → WittSubspaceNs702.WittSubspaceWittNs → IsWittSubspaceEqPred1368

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
