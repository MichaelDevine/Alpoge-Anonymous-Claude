import Proofs.MatrixLinear.ConstantTupleConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def PrimeStruct64 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) (wittSubspaceDef_564 T) θ ≤
    submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y') (wittSubspaceDef_564 T') θ

end Arithmetic2.ConstantTuple
