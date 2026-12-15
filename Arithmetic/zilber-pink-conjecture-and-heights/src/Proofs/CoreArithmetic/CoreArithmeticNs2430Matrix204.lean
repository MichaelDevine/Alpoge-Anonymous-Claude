import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixDef_204 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixMatrixDef_24 {A : Type} (t : WittSubspaceNs46 p) (w : Matrix Bool A (WittSubspaceNs46 p)) : Matrix Bool A (WittSubspaceNs46 p) :=
  matrixMatrixDef_234 (fun _ : Unit => false) (fun _ => true) t w

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
