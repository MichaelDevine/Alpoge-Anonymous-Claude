import Proofs.General.AuxDefs70
import Proofs.MvPolynomial.MvpolyMatrixComplexDefs2
import Proofs.MvPolynomial.MvpolyMatrixComplexEq24

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445.AuxNs366
variable (H : aux_sym_6941) {F : ℕ → ℕ} (g : AuxStruct114 F)
include H g
theorem aux_sym_3870 : complexDef_385 F :=
  AuxNs3854.aux_sym_3870 ⟨H.lv, H.aux_sym_10256, H.aux_sym_6849, H.aux_sym_1033, H.aux_sym_10261, H.it, H.ho, H.aux_sym_1028, H.ja, H.pr, H.id, aux_lem_18181 H, AuxStruct4.aux_lem_32112 (aux_sym_265 H) H.h2⟩ (aux_sym_2316 H) g
theorem aux_lem_12469 : auxDef_13555 F := AuxNs1170.aux_lem_12469 H.aux_sym_10261 H.aux_sym_1028 H.pr (aux_lem_14570 H) g (aux_sym_3870 H g)
theorem all : auxDef_5586 F → auxDef_5516 F → auxDef_14081 F → AuxNs1962 F → AuxNs6432 F → auxDef_12687 F → auxDef_12427 (aux_sym_8270^[9] F) := aux_lem_32130 H (fun _ => aux_lem_12469 H) g
theorem aux_decl_200 : auxDef_5586 F → auxDef_5516 F → auxDef_14081 F → AuxNs1962 F → AuxNs6432 F → auxDef_12687 F → auxDef_11663 (aux_sym_8270^[9] (aux_sym_8270^[9] F)) := aux_lem_18428 H (fun _ => aux_lem_12469 H) g
end aux_sym_4729.aux_sym_6445.AuxNs366
