import Proofs.WittSubspace.WittSubspaceNs82PolyMvpolyPoly
import Proofs.WittSubspace.FLogNormPart2

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.F
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def wittSubspaceDef_454 {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end Arithmetic2.WittSubspaceNs82
