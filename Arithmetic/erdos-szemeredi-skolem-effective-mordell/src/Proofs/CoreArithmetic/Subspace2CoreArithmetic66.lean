module
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLogPart2
public import Proofs.LinearRecurrence.Subspace2RecurrenceStep

public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_prop_lem_66 (h_step_hyp_29762 : IsComputableExistsPred36) (h_step_hyp_40528 : IsComputableIffPred2) :
    IsComputableIffPred4 := by
  intro hA C h_compact_hyp_6 hC
  obtain ⟨_, N', _, hN', _, hfin⟩ := h_step_hyp_29762 hA C h_compact_hyp_6 hC
  exact h_step_hyp_40528 N' hN' hfin

end Arithmetic2.Roth.Subspace2
