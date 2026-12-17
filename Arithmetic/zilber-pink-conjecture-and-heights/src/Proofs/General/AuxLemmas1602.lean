import Proofs.MvPolynomial.MvpolyMatrixFinrank28
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe10

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_5021.AuxNs5482
variable {F G : Sc}
theorem aux_decl_188 (h : aux_sym_10637 F G) (lin : aux_sym_556 F) (aux_sym_9323 : aux_sym_8373 F) : aux_sym_8800 G := aux_lem_27420 h.1 h.2 lin aux_sym_9323
theorem aux_sym_6069 (aut : aux_sym_9078.F.auxDef_11238) (h : aux_sym_10637 F G) (lin : aux_sym_556 F) (aux_sym_6015 : auxDef_2013 F) (tor : auxDef_11570 F) : auxDef_10986 G :=
  aux_lem_3368 aut h.1 h.2 lin (fun R n M l x b c => (aux_sym_6015 R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end aux_sym_4729.aux_sym_5021.AuxNs5482
