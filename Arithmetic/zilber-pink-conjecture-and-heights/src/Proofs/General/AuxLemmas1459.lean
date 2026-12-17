import Proofs.General.AuxLemmas1659
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero3

set_option autoImplicit false

namespace AuxNs893.J
open aux_sym_9078 AuxNs3166

theorem aux_sym_8372 : K.auxDef_3343 := fun _ _ _ aux_sym_1573 _ _ hτ h0 =>
  (aux_sym_3620.Q.gen (AuxNs4663.aux_lem_9904 ⟨⟩) (AuxNs4663.aux_lem_8387 ⟨⟩) (AuxNs4663.aux_lem_28573 ⟨⟩) (AuxNs4663.aux_lem_21486 ⟨⟩)
    (AuxNs4663.aux_lem_4379 ⟨⟩) (AuxNs4663.aux_lem_2819 ⟨⟩) aux_sym_1573.aux_sym_5190 aux_sym_1573.aux_sym_7594 hτ h0).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem aux_sym_6174 : mvpolyComplexFinsetDef_9 :=
  K.aux_sym_6174 aux_lem_23196 aux_sym_3620.aux_sym_5108.cut aux_sym_8372 (aux_lem_23234 ⟨⟩) (aux_lem_24674 ⟨⟩) (aux_lem_2279 ⟨⟩) (aux_lem_32951 ⟨⟩) (aux_lem_16167 ⟨⟩)
    (aux_lem_13603 ⟨⟩)

end AuxNs893.J
