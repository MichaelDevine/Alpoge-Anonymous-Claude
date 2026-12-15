module
public import Proofs.WittSubspace.RothWittPrime20

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsMvpolyPolyWeightedHomogLtPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ) (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) G).coeff j ∈
      submoduleAbsDef_16 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (w l : ℝ)) ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end Arithmetic2.Roth
