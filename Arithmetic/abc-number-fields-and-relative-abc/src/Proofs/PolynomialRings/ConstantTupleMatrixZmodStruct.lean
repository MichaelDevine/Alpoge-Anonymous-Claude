import Proofs.MatrixLinear.ConstantTupleAbs420Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def MatrixZmodStruct : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → absDef_420 l M ≤ absDef_420 l' M') ∧
  ∀ l M, absDef_420 l M ≤ (8 * M + 8) ^ (3 ^ l)

end Arithmetic2.ConstantTuple
