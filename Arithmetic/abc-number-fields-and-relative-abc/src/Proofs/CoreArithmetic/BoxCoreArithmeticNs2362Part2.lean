import Proofs.CoreArithmetic.CoreArithmeticNs134LogLePred24Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def CoreArithmeticNs2362 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U')) (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U') ∧
    A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊓ U')) (A.zmodZmodDef P U ⊓ A.zmodZmodDef P U')) (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U')

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
