import Proofs.WittSubspace.DDefsArtinGaloisNs1316
import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section
variable {R : Type} [CommRing R]
end

def wittPrimeDef_28 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

end Arithmetic2.D
