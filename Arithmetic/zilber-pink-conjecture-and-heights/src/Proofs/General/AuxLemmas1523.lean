import Proofs.General.AuxLemmas1485
import Proofs.MvPolynomial.MvpolyPolyMatrix214

set_option autoImplicit false
namespace AuxNs6549
open aux_sym_6671

def auxDef_11178 : Prop := Nonempty aux_sym_10109
def auxDef_1902 : Prop := ∀ _ : Unit, auxDef_11364
theorem aux_sym_376 (h : aux_sym_2962.auxDef_12067) : auxDef_11178 := ⟨⟨fun D => (h D).some⟩⟩
theorem aux_sym_545 (g : AuxStruct184) (S : aux_sym_10109) (e : auxDef_37 S) (h : aux_sym_6091 S) : auxDef_1902 := fun _ => g ⟨S, e, h⟩

end AuxNs6549
