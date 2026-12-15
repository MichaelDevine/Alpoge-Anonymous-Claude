import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

def IsAbsEqPred40 (O : WittSubspaceStruct198 X) (v : WittSubspaceAbstractNs p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | MatrixLinearNs2552 1 0 N} y ∧
    (y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))

def IsCoreArithmeticEqPred504 (g : MatrixLinearNs806 p m) (i : ℕ) : Prop := ∀ l, g.1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap 0 i l)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
