import Proofs.WittVector.WittNumberFieldPlace4
import Proofs.Polynomial.PolyMatrixRingHom2

namespace aux_sym_5167.D
open Polynomial

theorem aux_lem_6817 : mvpolyPolyRingHomDef_10 := by
  intro R S _ _ φ G H hG
  exact norm_of_poly_ring_hom_lem_2 (MvPolynomial.map φ) hG H

end aux_sym_5167.D
