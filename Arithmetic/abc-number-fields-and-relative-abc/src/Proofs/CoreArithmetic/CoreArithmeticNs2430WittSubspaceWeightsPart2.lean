import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmeticNs2942Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952Part2

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

open Classical in
def WittSubspaceWeightsNs10 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β', IsConvexMeasureLePred8 (fun i => a (top β', i)) fun i => a (bot β', i)) →
    MvpolyPolyStruct304 ξ κ Z w (top β) (bot β) (coreArithmeticDef_1952 (top β) (bot β) j)
      (insert ((s.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)) (Finset.univ.image fun v => ((N v : WittSubspaceNs46 p).coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p))) c →
    MatrixZmodStruct2 ξ κ Z w top bot N s a (θ • coreArithmeticDef_1952 (top β) (bot β) j) (θ • c)

def CoreArithmeticNs2086 : Prop := CombinatoricsGraphNs272 → CombinatoricsGraphNs920 → CoreArithmeticNs2942 → WittSubspaceNs594 → WittSubspaceWeightsNs10 →
  WittSubspaceNs1046 → WittSubspaceRuleNs6 → WittSubspaceNs702.WittSubspaceWittNs → IsWittSubspaceEqPred1368

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
