module
public import Proofs.WittSubspace.CoreCoreArithmeticInj

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField

def GaloisStruct26 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : CoreArithmeticInjNs2 L) (q : ℕ) (y : L),
  Over w q → (∀ h, IsCoreArithmeticLePred428 w h → h y = y) → ∃ n : ℤ, matrix_linear_eventually_lem_124 w q y = n

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
