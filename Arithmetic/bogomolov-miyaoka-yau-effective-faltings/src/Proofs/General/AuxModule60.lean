import Proofs.General.TraceDefs2
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom10
import Proofs.Derivation.DerivationSubmoduleAlgHom6
import Proofs.Submodule.FinrankSubmoduleLinearMapNeZero
import Proofs.Submodule.SubmoduleAlgHomNnreal2

namespace aux_sym_5167.AuxNs6291.AuxNs105

theorem done (h : AuxNs338) : auxDef_6194 ∧ auxDef_4161 ∧ auxDef_12150 ∧ ValuationNormNnrealStruct ∧ AuxNs5246 :=
  have c := h.aux_sym_5632
  have a := h.fld_761 c
  have G : aux_decl_563 := ⟨c, a, h.fld_447 c a⟩
  have K := h.loc G
  have W := (h.aux_sym_4531 G K).1
  have m := (h.fld_408 G K W).1
  have r := h.aux_lem_220
  ⟨aux_lem_24054 a, aux_lem_23546 (aux_lem_24054 a) r.aux_sym_940 r.connected,
    aux_lem_30230 c a m W.aux_sym_4531 W.fld_842 r.aux_sym_6983 r.aux_sym_940 r.fld_1364 (aux_lem_2777 c m W.aux_sym_4531 W.fld_842 r.connected)
      (aux_lem_23424 G K (h.nodal G K W m).2), a, W.aux_sym_4531⟩

end aux_sym_5167.AuxNs6291.AuxNs105
