import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def IsWittTeichmullerPrimeExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittSubspaceNs46 p), ∃ t : ℕ → AlgClosureLoc6 p,
  (p : WittSubspaceNs46 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
