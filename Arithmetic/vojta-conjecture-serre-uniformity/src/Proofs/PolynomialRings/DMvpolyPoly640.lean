import Proofs.PolynomialRings.DDefsArtinGaloisNs1316

namespace Arithmetic2.D
open Polynomial

noncomputable def mvpolyPolyDef_640 : (ArtinGaloisNs1316 ℚ)[X] := X ^ 2 - C (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6)

def IsPolynomialRingsEqPred840 : Prop := Data2 3 2 mvpolyPolyDef_640 1 0 0

end Arithmetic2.D
