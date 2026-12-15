import Proofs.PolynomialRings.Arithmetic2MvpolyPolySupp

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

def wittPrimeDef_26 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    CoreArithmeticNs16 K (fun _ : ι × Fin d => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) (c q.2 a) * threeSiteGhzOrWittVar p
        (fun _ : ι × Fin d => n) K (q.1, a))

end Arithmetic2
