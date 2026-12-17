import Proofs.General.AuxLemmas1523
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs4

set_option autoImplicit false
namespace AuxNs6549
open aux_sym_6671

def auxDef_3808 : Prop := ∀ S, auxDef_37 S → aux_sym_6091 S
def AuxNs475 : Prop := ∀ _ : ∀ S, auxDef_37 S, auxDef_11364
theorem aux_sym_7163 (ht : H.auxDef_3133) (sz : ∀ S, H.aux_sym_7072 S) (aux_sym_6549 : H.auxDef_3294) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (cls : H.auxDef_6581) (s1 : H.AuxNs2056 true)
    (s2 : H.AuxNs2056 false) (aux_sym_1814 : H.auxDef_3158) (aux_sym_4629 : finrankDef_51) (aux_sym_5630 : auxDef_10135) (aux_sym_10448 : ∀ S, H.auxDef_1514 S) : auxDef_3808 :=
  aux_sym_4730.aux_sym_4785 ht sz aux_sym_6549 aux_sym_10256 aux_sym_5212 cls s1 s2 aux_sym_1814 aux_sym_4629 aux_sym_5630 aux_sym_10448
theorem aux_decl_162 (g : AuxStruct184) (s : auxDef_11178) (h : auxDef_3808) : AuxNs475 := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end AuxNs6549
