import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_16402 : auxDef_4347 := by
  intro hG h_step_24630 aux_sym_5944 hL L Ω F _ _ _ _ _ _ b S V hb hV f w hn hw hf
  have ch := h_step_24630 L Ω F b S V hb hV f hn.full
  rcases (aux_sym_5944 L Ω F b S V hb hV f hn.full).2 w hw hf with ⟨i, rfl⟩ | ⟨β, hβ, h⟩
  · obtain ⟨P, hP, -⟩ := (ch.fibre 0).2 i
    exact ⟨⟨i, P⟩, hP, fun h => absurd ((hG L Ω F b hb _ f).2 (ch.aux_sym_3533 i)).1 h.ne, fun a ha => ha.2.1⟩
  · refine ⟨β, hβ, fun h1 => by_contra fun h2 => ?_, fun a ha => ?_⟩
    · have := w.map_sub_lt h1 (h f ch.self)
      rw [sub_sub_cancel, hw, hb.const _ h2] at this
      exact lt_irrefl _ this
    · obtain ⟨s, hs, h1, h2⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
      have h3 := w.map_one_add_of_lt (h s hs)
      have h4 := (ch.val _ h2 w hw hf).1
      simp only [h1, aux_sym_2745, map_one, add_sub_cancel] at h3
      rwa [map_mul, h3, one_mul] at h4

end aux_sym_5167.AuxNs6291.AuxNs6813
