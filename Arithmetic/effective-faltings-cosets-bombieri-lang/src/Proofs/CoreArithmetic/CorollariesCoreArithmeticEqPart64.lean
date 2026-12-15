module
public import Proofs.LinearRecurrence.CorollariesSeparableLePred6

public section

namespace Corollaries

theorem core_arithmetic_eq_lem_25306 : IsLinearRecurrenceEqPred64 := by
  intro h_step_hyp_6094 h_step_hyp_17144 htail f hf k hk
  exact (h_step_hyp_17144 f).2 k (by omega) (h_step_hyp_6094 1 _ k hk ((h_step_hyp_17144 f).1 (htail f hf)))

end Corollaries
