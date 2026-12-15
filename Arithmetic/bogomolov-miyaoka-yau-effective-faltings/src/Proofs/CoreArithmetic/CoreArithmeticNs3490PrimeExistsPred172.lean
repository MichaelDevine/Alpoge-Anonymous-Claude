import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero
import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm

def IsPrimeExistsPred172 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittWittStruct p c → ∃ π : ∀ N : ℝ, CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) dep →ₗ[PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p] SubmoduleStruct50 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) N,
    ConvexMeasureConeNs4 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) π (prodDef_148 p dep c (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) ∧
      ∀ y : ι → WittSubspaceNs46 p, IsMvpolyPolyLePred66 π (wittProdDef dep c (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) y) y

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
