import Proofs.General.AuxDefs32
import Proofs.IntermediateField.IntermediateFieldValuationPolyNeZero4
import Proofs.Valuation.ValuationPolyLocalRingEq4

namespace aux_sym_5167.AuxNs99

theorem aux_lem_19253 (_h : AuxStruct226) : AuxNs362 := by
  intro K L _ _ _ _ _ _ W hW
  have h1 := AuxNs2048.aux_lem_22601 W
  have h2 := AuxNs2048.aux_lem_1540 W hW
  refine ⟨h1, h2, fun V => ⟨AuxNs2048.aux_sym_262 V, AuxNs2048.aux_sym_42 V, AuxNs2048.aux_iff_lem_1669 V,
    fun x hx => ⟨AuxNs2048.aux_lem_29379 V hx, AuxNs2048.aux_sym_3533 V hx⟩⟩, fun b => ?_, fun Q => AuxNs2048.aux_iff_lem_2021 Q⟩
  have := AuxNs2048.aux_sym_262 b.1
  exact AuxNs2048.aux_iff_lem_2079 b

end aux_sym_5167.AuxNs99
