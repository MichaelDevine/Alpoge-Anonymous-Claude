import Proofs.MvPolynomial.MvpolyPolyAlgHom53
import Proofs.Polynomial.PolyMatrixRingHom7

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

theorem mvpoly_alg_hom_eq_of_poly_lem (L : Type) [Field L] [Algebra F L] {G : (AuxStruct153 F)[X]} (hG : G.Monic) (H : (AuxStruct153 F)[X]) :
    MvPolynomial.map (algebraMap F L) (aux_sym_81 G H) = aux_sym_81 (lift L G) (lift L H) :=
  norm_of_poly_ring_hom_lem_2 (MvPolynomial.map (algebraMap F L)) hG H

end aux_sym_4781.AuxNs1710.aux_sym_7744
