import Proofs.General.AuxLemmas88
import Proofs.General.AuxLemmas577
import Proofs.NumberField.NumberFieldMatrixFinrank29

namespace AuxNs4536

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2305 AuxNs4304

def AuxNs6767 : Prop := AuxNs1812 ∧ (auxDef_5716 fun g d => _root_.ack 9 (g + d + 5)) ∧
  (idealLogFinsetDef_3 fun g d => _root_.ack 9 (g + d + 5)) ∧ auxDef_8407 fun g d => _root_.ack 9 (g + d + 5)

theorem aux_lem_4855 (h : AuxNs98.auxDef_255) : AuxNs6767 := by
  obtain ⟨aux_sym_4681, named, sizes, mono⟩ := h
  have good := AuxNs5279.aux_lem_5382
  have low := AuxNs5279.aux_sym_4452 4
  generalize AuxNs5279.aux_decl_196 = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => aux_sym_1727 K (n + t)) (fun t n => aux_sym_1727 K (n + t)) (AuxNs4577.aux_sym_3533 good)
  have le (g d : ℕ) := ((sizes _ _).2 (aux_sym_1727 K) good.aux_sym_1727 (fun t n => (congrArg (aux_sym_1727 K) (add_comm n t)).le)
    (fun t n => (congrArg (aux_sym_1727 K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨aux_sym_4681, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end AuxNs4536
