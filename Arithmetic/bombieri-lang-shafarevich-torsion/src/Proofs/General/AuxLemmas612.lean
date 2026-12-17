import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5

set_option autoImplicit false
namespace aux_sym_9017.AuxNs6253
theorem aux_sym_8816 : aux_sym_9017.auxDef_12068 := by
  intro aux_sym_4440 aux_sym_5928 k _ _ _ N δ d
  choose μ hμ using aux_sym_4440 k N
  obtain ⟨B, hB⟩ := aux_sym_5928 μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z aux_sym_5944 => ?_⟩
  obtain ⟨i, e, l, aux_sym_1945, n⟩ := c Z aux_sym_5944
  exact ⟨i, aux_sym_1945.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z aux_sym_1945 e' h)⟩
end aux_sym_9017.AuxNs6253
