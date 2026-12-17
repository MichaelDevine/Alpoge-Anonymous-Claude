import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_29384 : auxDef_4406 := open CategoryTheory AlgebraicGeometry in by
  intro h_step_21885 aux_sym_3059 h_step_42853 aux_sym_3307 h_step_38491 h_step_36324 h_step_41075 h_step_15831 h_step_52251 aux_sym_1388 h_step_32303 F _ _ C w O hO
  have : IsDiscreteValuationRing O := (h_step_21885 F C.field w O ∅ C.aux_sym_2928 hO).1.1
  have hgen : auxDef_11259 F C.field C.aux_sym_2928 := (h_step_32303 F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := aux_sym_3307 F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := h_step_38491 F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := h_step_42853 O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (h_step_21885 F C.field w O 𝒜 C.aux_sym_2928 hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, aux_sym_4595⟩ := aux_sym_3059 F C.field w O C.aux_sym_2928 hO hgen hw
    have h_step_1004 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := h_step_41075 O C.field φ h_step_1004
    obtain ⟨h_step_1732, hsmooth⟩ := h_step_15831 O C.field φ G h_step_1004
    obtain ⟨G', i', h_step_55771⟩ := h_step_52251 F C.field O φ G h_step_1004
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := aux_sym_1388 F C.field φ G' (h_step_32303 F C).1 hφ
    obtain ⟨e2, aux_sym_5187⟩ := (h_step_36324 F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (aux_sym_4595 ψ hψ).1), h_step_1732 (fun ψ hψ => (aux_sym_4595 ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, aux_sym_5187]⟩
    simpa using sq.paste_horiz h_step_55771

end aux_sym_5167.AuxNs2369
