import Proofs.General.AuxLemmas1523
import Proofs.General.AuxLemmas1670

set_option autoImplicit false
namespace AuxNs6549
open aux_sym_6671

def aux_sym_1183 : Prop := ∀ _ : Unit, auxDef_5437
theorem aux_decl_177 (h : aux_sym_10271.auxDef_5662) (aux_sym_1033 : F.auxDef_6035) (ch : E.aux_sym_8136) (pl : AuxNs2424.auxDef_6416) (en : Top.auxDef_407) (aux_sym_484 : AuxNs5964.auxDef_11381) (S : aux_sym_10109) (env : aux_sym_4504.primeComplexDef S) : aux_sym_1183 :=
  fun _ => aux_sym_10271.top h aux_sym_1033 ch pl en aux_sym_484 ⟨S, env⟩

end AuxNs6549
