import Proofs.CoreArithmetic.CoreArithmeticNs2854ConvexMeasureNs4Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsLogLePred24 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    IsPadicValLogPrimeLePred (fun ℓ => A.B.suppSumDef ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.Below (fun P => dist (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.suppSumDef ℓ y z) ∧
    A.Below (fun P => tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) - tensorLiouvilleDef_126 y z) (fun ℓ => 4 * R * A.B.suppSumDef ℓ y z)

def CoreArithmeticNs846 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    IsPadicValLogPrimeLePred (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U') (4 - A.deg_ne_lem U - A.deg_ne_lem U') ∧
    A.deg_ne_lem U + A.deg_ne_lem U' - 4 ≤ A.deg_ne_lem (U ⊔ U') ∧ A.deg_ne_lem U + A.deg_ne_lem U' - 4 ≤ A.deg_ne_lem (U ⊓ U') ∧
    A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U'))
        (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U') ∧
    A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊓ U')) (A.zmodZmodDef P U ⊓ A.zmodZmodDef P U'))
        (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U')

def ConvexMeasureNs602 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y : A.M.F) (R : ℕ) (l : ℤ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → -A.deg_ne_lem (y.step l) ≤ A.D y

def ConvexMeasureNs330 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y : A.A₀.M.F) (R : ℕ), A.A₀.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → A.ConvexMeasureNs4 R (A.d₀.D y) (A.B.prodDef_38 y)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
