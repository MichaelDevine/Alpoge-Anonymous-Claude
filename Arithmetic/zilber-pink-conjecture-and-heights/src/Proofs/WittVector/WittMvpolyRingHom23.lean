import Proofs.WittVector.WittMvpolySubmodule7
import Proofs.WittVector.WittMvpolyPoly90

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 MvPolynomial

theorem aux_lem_26469 : primeDef_183 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [witt_ring_hom_eq_lem_2, Algebra.algebraMap_self, RingHom.id_apply]
  refine eq_of_coeff_lem_11 (fun k hk => ?_) x
  rw [WittVector.map_coeff, coeff_eq_lem_35 hp l i hk, RingHom.coe_coe, map_pow, aux_lem_23598, wittDef_14,
    witt_coeff_eq_lem_25 hp]
  rfl

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
