module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

theorem poly_eq_lem_308 : IsProdMemPred := by
  intro f S m
  simp [polynomialRingsDef_652, Polynomial.eval_prod, Polynomial.eval_comp]

end Arithmetic2.LinearRecurrenceNs154
