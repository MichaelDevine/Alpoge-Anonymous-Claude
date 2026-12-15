import Proofs.WittSubspace.WittSubspaceNs82TargetCoeffSum4Part2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

def polyMvpolyPolyDef_2 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def WittSubspaceWittNs4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (coeffSumDef_4 G 0 1) →
    ∀ (h_step_hyp_61374 : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (u w : Polynomial (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
        IsUnit h_step_hyp_61374 →
      u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374 →
      ∃ θ : Fin q → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (coeffSumDef_4 G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end Arithmetic2.WittSubspaceNs82
