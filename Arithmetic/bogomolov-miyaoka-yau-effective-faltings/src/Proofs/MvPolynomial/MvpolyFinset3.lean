import Proofs.WittVector.WittMvpolySubmodule7

namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944 MvPolynomial

theorem aux_lem_19235 : primeDef_24 := by
  intro p _ ι _ dep c K _ y hc
  rw [auxDef_253, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [witt_eq_of_ring_hom_lem_11, constantCoeff_X, eq_of_witt_lem_19 hc]

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
