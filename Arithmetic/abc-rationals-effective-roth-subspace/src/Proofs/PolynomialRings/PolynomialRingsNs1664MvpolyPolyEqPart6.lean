import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2
import Proofs.MatrixLinear.ExplicitBoundsMatrixCoeffEq

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

theorem mvpoly_poly_eq_lem_1598 (L : Type) [Field L] [Algebra F L] {G : (ArtinGaloisNs1316 F)[X]} (hG : G.Monic) (H : (ArtinGaloisNs1316 F)[X]) :
    MvPolynomial.map (algebraMap F L) (tensor_liouville_le_lem_2 G H) = tensor_liouville_le_lem_2 (lift L G) (lift L H) :=
  matrix_linear_eq_lem_9520 (MvPolynomial.map (algebraMap F L)) hG H

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
