module
public import Proofs.ArtinGalois.CurvesDerivDvd16
public import Proofs.ArtinGalois.CurvesFlowArtinGaloisEq
public import Proofs.PolynomialRings.CurvesPointPolynomialRingsEq
public import Proofs.PolynomialRings.CurvesWittCoeffEq
public import Proofs.ArtinGalois.CurvesTaylorCoeff24
public import Proofs.PolynomialRings.CurvesArtinGalois2202
public import Proofs.ArtinGalois.CurvesValuationLt282

@[expose] public section

namespace Corollaries.Curves

theorem core_arithmetic_eq_lem_13850 : IsArtinGaloisEqPred576 :=
  artin_galois_eq_lem_3314 artin_galois_eq_lem_8090 coeff_mem_lem_44
    abs_eq_lem_244 artin_galois_eq_lem_8244 polynomial_rings_eq_lem_3434
    artin_galois_eq_lem_3116

end Corollaries.Curves
