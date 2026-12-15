module

public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def IsWittTeichmullerPrimeExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittSubspaceNs46 p), ∃ t : ℕ → AlgClosureLoc6 p,
  (p : WittSubspaceNs46 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
