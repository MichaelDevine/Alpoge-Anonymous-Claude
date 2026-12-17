import Proofs.Measure.MeasureMod
import Proofs.General.Log
import Proofs.General.AuxLemmas6
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinset
import Proofs.General.AuxLemmas383
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank5
import Proofs.Scheme.SchemeAlgHom2
import Proofs.Scheme.SchemeSheafLinIndepExists
import Proofs.NumberField.NumberFieldKaehlerMatrixLe

namespace aux_sym_5167.AuxNs2305.AuxNs2522
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886

theorem aux_sym_6453 : aux_decl_789 := (aux_lem_10981 aux_lem_26686 aux_lem_12158 aux_lem_42 aux_le_lem_10669).1

theorem aux_lem_30939 : AuxNs2072 fun g n d => ack 28 (g + n + d + 5) :=
  (aux_lem_10981 aux_lem_26686 aux_lem_12158 aux_lem_42 aux_le_lem_10669).2.1

theorem aux_lem_29507 : numberFieldRingHomAlgHomDef_6 fun g n d => ack 28 (g + n + d + 5) :=
  (aux_lem_10981 aux_lem_26686 aux_lem_12158 aux_lem_42 aux_le_lem_10669).2.2

theorem aux_lem_21538 : finrankDef_32 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  aux_lem_13666 aux_lem_24929 aux_lem_23569 aux_lem_10229 _ _ _ m _
    (fun x hx => aux_sym_2750 K A x hx.isIntegral) hm (aux_lem_30939 n K A hA S hS m hm)

theorem aux_sym_7348 : AuxNs5070 := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := intermediate_field_number_field_eq_lem g
  obtain ⟨m, hm, -⟩ := aux_lem_30456 K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => aux_lem_7915 K L a A⟩

end aux_sym_5167.AuxNs2305.AuxNs2522
