import Proofs.PolynomialRings.AMvpolyPoly726
import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansion

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (sig)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

namespace WittSubspaceNs870

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def ArtinGaloisStruct12 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r),
    threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r)]

end WittSubspaceNs870
open WittSubspaceNs870

end Arithmetic2.A
