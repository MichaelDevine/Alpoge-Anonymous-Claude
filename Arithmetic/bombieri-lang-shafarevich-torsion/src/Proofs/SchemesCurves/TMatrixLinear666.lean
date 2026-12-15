import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap
import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

def matrixLinearDef_666 {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ) (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end SchemesCurvesNs286.T
