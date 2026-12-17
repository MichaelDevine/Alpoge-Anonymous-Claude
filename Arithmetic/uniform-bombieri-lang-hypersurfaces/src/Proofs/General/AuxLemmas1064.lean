import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldValuationDerivation57
set_option autoImplicit false

namespace AuxNs2186.aux_sym_3068.W

theorem aux_sym_5353 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631) : AuxNs2186.W.auxDef_4493 := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (aux_lem_29297 aux_sym_7649 aux_sym_1466 aux_sym_1508 fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β aux_sym_3389 aux_sym_8407 a => (aux_lem_29297 aux_sym_7649 aux_sym_1466 aux_sym_1508 fg d δ fun j n => a _ (m j n)).2 β aux_sym_3389 aux_sym_8407⟩

end AuxNs2186.aux_sym_3068.W
