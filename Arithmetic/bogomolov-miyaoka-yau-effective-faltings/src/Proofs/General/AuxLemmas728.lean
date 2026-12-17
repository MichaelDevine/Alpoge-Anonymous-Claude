import Proofs.IntermediateField.IntermediateFieldPolyLocalRingNonempty
import Proofs.IntermediateField.IntermediateFieldPolyTrace9

namespace aux_sym_5167.AuxNs99
open AuxNs4107

theorem aux_lem_545 (h : AuxStruct214) : AuxNs101 := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : polyAlgHomCoeffDef_3 W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := aux_nonempty_lem_75 h.fld_2861 W hf
  have := aux_sym_6463.V.aux_lem_9664 hf
  obtain ⟨R, hR⟩ := aux_lem_26219 hf g ne
  have g' : AuxNs417 W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (aux_iff_lem_1516 hR).2⟩
  refine ⟨aux_lem_4370 hR, ne, aux_lem_29062 h hW f, aux_lem_12727 f, aux_lem_26437 h hW hf g', aux_lem_7223 h hW hf g', poly_aeval_eq_lem_26 h hW hf g',
    fun V hV x hx => ?_, aux_lem_19153 hR⟩
  obtain ⟨s, h1, h2, h3⟩ := aux_eq_lem_8017 hR hV hx
  exact eq_of_poly_aeval_lem_7 g (poly_aeval_eq_lem_26 h hW hf g') hV h1 h2 h3

end aux_sym_5167.AuxNs99
