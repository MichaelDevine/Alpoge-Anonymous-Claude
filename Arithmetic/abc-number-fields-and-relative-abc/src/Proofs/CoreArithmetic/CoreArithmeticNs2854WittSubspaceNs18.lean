import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticGenerators

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

class WittSubspaceNs18 (σ : Type) where
  int : σ → Bool

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : WittSubspaceNs18 (MatrixLinearNs1586 dep) := ⟨Prod.snd⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
