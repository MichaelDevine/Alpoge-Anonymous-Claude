module
public import Proofs.IntermediateField.IntermediateFieldFinrankLinIndep
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank9

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs5624
open Module

theorem aux_lem_9090 : ringHomAlgHomSubfieldDef := by
  intro L K L₃ K₃ L' K' _ _ _ _ _ _ _ _ _ _ p q j c φ β hK hpq aux_sym_446 hφ hβ hfin
  subst hβ
  obtain ⟨f, hfq, hf⟩ := AuxNs4712.aux_lem_4996 β c φ
    (alg_hom_of_ring_hom_subfield_lem p q hK hpq aux_sym_446) hφ hfin
  exact ⟨f, hfq, hf.1, hf⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs5624
