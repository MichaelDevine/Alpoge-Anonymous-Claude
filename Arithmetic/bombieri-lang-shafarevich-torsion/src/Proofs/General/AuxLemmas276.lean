import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.Finset.FinsetISupSum
set_option autoImplicit false

theorem aux_sym_3085.P.aux_decl_321 : aux_sym_3085.auxDef_13919 := fun _ _ _ _ _ L _ _ _ _ c aux_sym_2268 g aux_sym_7789 hn cg =>
  aux_sym_3085.P.AuxNs163.aux_decl_21 aux_sym_2268 (L := L) c.ne (fun a b => (c.add a b).imp fun _ h q => congrFun h.2 q) g.1 g.2 aux_sym_7789 hn cg
