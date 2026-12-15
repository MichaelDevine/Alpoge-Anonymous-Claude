import Proofs.MatrixLinear.ConstantTupleConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def ArtinGaloisNs674 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], mvpolyPolyDef_666 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ mvpolyPolyDef_666 d n M) →
        Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ'

def MatrixZmodStruct : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → absDef_420 l M ≤ absDef_420 l' M') ∧
  ∀ l M, absDef_420 l M ≤ (8 * M + 8) ^ (3 ^ l)

end Arithmetic2.ConstantTuple
