import Proofs.Galois.GaloisIntermediateFieldNumberField18
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyIff
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.C aux_sym_7646.K.AuxStruct27

namespace aux_sym_7646.L

theorem aux_lem_24990 : AuxStruct259 → idealAlgHomCardDef_2 := by
  intro o
  obtain ⟨G, aux_sym_1208, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), aux_sym_1208.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.aux_sym_515.aux_decl_21 o g f
  exact C.aux_sym_515.aux_sym_1184.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end aux_sym_7646.L
