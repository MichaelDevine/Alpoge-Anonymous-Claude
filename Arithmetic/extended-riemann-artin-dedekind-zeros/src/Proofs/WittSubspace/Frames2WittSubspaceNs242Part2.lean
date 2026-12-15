module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408

def WittSubspaceNs242 : Prop := CoreArithmeticNs2248 → WittSubspaceNs986 → WittSubspaceNs888 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ =>
  IsMatrixZmodExistsPred6 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : MatrixLinearNs370.AlgClosureLoc6 p), α ≠ γ → MatrixLinearNs1134 (fun ω α => E α ω) → (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittSubspaceNs46 p)).updateRow α
      (Pi.single α (1 : WittSubspaceNs46 p) + ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : WittSubspaceNs46 p) : σ → WittSubspaceNs46 p)))
      a = ζ E a

def WittSubspacePointsNs2 : Prop := CoreArithmeticNs2248 → IsWittSubspaceEqPred638 → CoreArithmeticNs3982 → CoreArithmeticNs1820 → WittSubspaceNs986 → WittSubspaceNs888 → WittSubspaceNs242 →
  IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (u : σ → WittSubspaceNs46 p),
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ α, (p : WittSubspaceNs46 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
