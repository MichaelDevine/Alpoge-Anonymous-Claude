import Proofs.MvPolynomial.MvpolyMatrixComplex64

set_option autoImplicit false
namespace AuxNs3674
open aux_sym_2832

def auxDef_4443 : Prop := finrankComplexDef_4 AuxNs366
def AuxNs4553 : Prop := subgroupDef_41 ∧ subgroupDef_17
theorem aux_lem_29753 (s : auxDef_4493) (aux_sym_3374 : auxDef_2580) (ind : auxDef_3543) (aux_sym_7770 : auxDef_7059) (aux_sym_1525 : aux_sym_220.auxDef_3938) (a : auxDef_4443) : AuxNs4553 :=
  have z := aux_sym_3374 _ s (ind _ s a)
  ⟨aux_sym_7770 z, aux_sym_1525 z⟩
end AuxNs3674
