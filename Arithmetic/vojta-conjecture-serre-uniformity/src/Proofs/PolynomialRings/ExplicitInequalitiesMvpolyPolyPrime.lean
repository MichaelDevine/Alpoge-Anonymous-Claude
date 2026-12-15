module
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
public import Proofs.PolynomialRings.ExplicitInequalitiesMvpolyPolySupp

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

def IsMvpolyPolyPrimeExistsPred66 : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], absDef_42 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoreArithmeticNs16 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleAbsDef_16 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ absDef_42 S N₁ ∧ IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
