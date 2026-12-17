import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_662 : auxDef_10843 := by
  intro aux_sym_9179 h_step_37631 h_step_36324 h_step_41075 h_step_53000 h_step_32303 F _ _ C
  obtain ⟨hff, h_step_39156, -, -⟩ := h_step_32303 F C
  obtain ⟨hfd, hH⟩ := (aux_sym_9179 F C.field).2 hff
  refine ⟨h_step_39156 ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := h_step_41075 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := h_step_53000 F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (h_step_36324 F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := h_step_37631 F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold AuxNs41
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, aux_sym_2928, h_step_39156]

end aux_sym_5167.AuxNs2369
