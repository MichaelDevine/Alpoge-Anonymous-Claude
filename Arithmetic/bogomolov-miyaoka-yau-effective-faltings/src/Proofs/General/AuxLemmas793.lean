import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem aux_lem_31932 : AuxNs6659 := by
  intro h_step_206 h_step_4820 aux_sym_2075 L K _ _ _ _ X n b q w hn hX hw
  refine h_step_4820 L K n (X.aux_sym_7565 b) (h_step_206 L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, h_step_7839⟩ := aux_sym_2075 L K n (X.aux_sym_7565 b) (h_step_206 L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq h_step_7839
  rw [← h_step_7839]
  exact h

end aux_sym_5167.AuxNs4562
