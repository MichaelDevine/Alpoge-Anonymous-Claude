module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.PolynomialRings.CoreArithmeticNs3454PointArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois2712
public import Proofs.TensorLiouville.CoreArithmeticNs3454TensorLiouvilleMem
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois4
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois2
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois982

@[expose] public section

namespace Corollaries.Curves

theorem SchemesCurvesNs32 : CombinatoricsGraphNs30 := by
  intro k K _ _ _ _ D t hK hD A _ s hs
  exact Arithmetic2.CoreArithmeticNs3454.polynomial_rings_ne_zero_lem_302
    (Arithmetic2.CoreArithmeticNs3454.artin_galois_eq_lem_6810 Arithmetic2.CoreArithmeticNs3454.abs_eq_lem_396 Arithmetic2.CoreArithmeticNs3454.artin_galois_eq_lem_5558
      Arithmetic2.CoreArithmeticNs3454.deriv_eq_lem_586 Arithmetic2.CoreArithmeticNs3454.artin_galois_eq_lem_950)
    Arithmetic2.CoreArithmeticNs3454.tensor_liouville_exists_lem_18 k K hK D t hD A s hs

end Corollaries.Curves
