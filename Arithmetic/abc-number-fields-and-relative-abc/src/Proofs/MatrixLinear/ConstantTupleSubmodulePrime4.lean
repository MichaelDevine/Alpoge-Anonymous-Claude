import Proofs.PolynomialRings.ConstantTuplePolynomialRings244Part2
import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.PolynomialRings.ConstantTupleMatrixZmodStruct

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def submodulePrimeDef_4 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (j : ℕ) :
        Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ submoduleAbsDef_20 p _ n k r ⊔ null p _ n k r τ γ U j) * IsSubmoduleAbsLePred p _ _ 1 k
end

end Arithmetic2.ConstantTuple
