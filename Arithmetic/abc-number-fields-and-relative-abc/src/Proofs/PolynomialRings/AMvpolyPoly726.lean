import Proofs.PolynomialRings.AMatrixLinear134

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

def mvpolyPolyDef_726 (r : ℕ) : MvPolynomial (ArtinGaloisFramesNs r) ℤ :=
  tensorPower r 0 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 1) + X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * tensorPower r 1 * X (ArtinGaloisFramesNs.q 2))
def mvpolyPolyPrimeDef_4 (r : ℕ) : MvPolynomial (ArtinGaloisFramesNs r) ℤ :=
  tensorPower r 1 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 0) - X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * tensorPower r 0 * X (ArtinGaloisFramesNs.q 2))

end Arithmetic2.A
