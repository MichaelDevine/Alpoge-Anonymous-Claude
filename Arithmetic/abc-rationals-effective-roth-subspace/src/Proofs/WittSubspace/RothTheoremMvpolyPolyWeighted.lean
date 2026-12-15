import Proofs.WittSubspace.RothTheoremWittPrime20

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsMvpolyPolyWeightedHomogLtPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) G).coeff j ∈
      submoduleAbsDef_16 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (w l : ℝ))
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ExplicitBounds.RothTheorem
