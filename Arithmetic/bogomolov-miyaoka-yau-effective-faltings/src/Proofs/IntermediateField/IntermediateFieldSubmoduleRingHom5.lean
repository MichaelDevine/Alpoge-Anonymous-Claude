import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom4

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open IntermediateField AuxNs4657 AuxNs6757

theorem aux_lem_14451 : auxDef_10257 := by
  intro hK hV h_step_34467 g hg Ω F _ _ _ _ hG
  have := hG.aux_sym_5632
  have := hG.aux_sym_5632.fld_78
  have aux_sym_9179 := h_step_34467 g hg Ω F hG
  have aux_sym_8526 : AuxNs5990 (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    of_ring_hom_alg_hom_lem_20 _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, aux_sym_9179.1, ?_,
    aux_lem_542 hK aux_sym_9179.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : AuxNs5990 σ.toAlgHom.toRingHom (j : F →+* F) :=
      of_ring_hom_alg_hom_lem_20 _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j aux_sym_8526 hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.aux_sym_5632.aux_sym_1031
    obtain ⟨D, hD⟩ := hK.aux_sym_5632.aux_sym_4124 Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.aux_sym_9598 Ω F X (hG.aux_sym_9579 ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ aux_sym_8526 X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (aux_sym_10631 Ω F : Set F) := aux_sym_9179.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (aux_sym_10631 Ω F : Set F) ≤
        (adjoin Ω (aux_sym_10631 Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end aux_sym_5167.AuxNs6291.AuxNs395
