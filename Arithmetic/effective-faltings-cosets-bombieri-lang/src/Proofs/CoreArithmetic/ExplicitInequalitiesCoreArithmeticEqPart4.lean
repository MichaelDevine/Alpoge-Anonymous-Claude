module
public import Proofs.LinearRecurrence.ExplicitInequalitiesPrimeSeparableIff
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2900

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

theorem core_arithmetic_eq_lem_23520 : IsPrimeSeparableIffPred := by
  intro f hsep k hk
  rw [Arithmetic2.LinearRecurrenceNs154.sum_eq_lem_1154 Arithmetic2.LinearRecurrenceNs154.card_eq_lem_320
    (Arithmetic2.LinearRecurrenceNs154.combinatorics_graph_prop_lem_326 Arithmetic2.LinearRecurrenceNs154.card_eq_lem_320 Arithmetic2.LinearRecurrenceNs154.core_arithmetic_eq_lem_2550
      Arithmetic2.LinearRecurrenceNs154.combinatorics_graph_eq_lem_5956 Arithmetic2.LinearRecurrenceNs154.combinatorics_graph_lt_lem_744) Arithmetic2.LinearRecurrenceNs154.combinatorics_graph_eq_lem_5394 f hsep k hk]
  exact Corollaries.core_arithmetic_eq_lem_19008 f hsep k hk

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
