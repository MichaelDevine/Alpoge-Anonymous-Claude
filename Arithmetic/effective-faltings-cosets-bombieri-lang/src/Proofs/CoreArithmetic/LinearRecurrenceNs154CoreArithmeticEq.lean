module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

theorem core_arithmetic_eq_lem_11180 : IsLinearRecurrenceEqPred54 := by
  intro g a
  unfold Corollaries.coeffNatDegSumDef_18
  simp only [one_pow, mul_one]
  rw [eval_eq_sum_range]

end Arithmetic2.LinearRecurrenceNs154
