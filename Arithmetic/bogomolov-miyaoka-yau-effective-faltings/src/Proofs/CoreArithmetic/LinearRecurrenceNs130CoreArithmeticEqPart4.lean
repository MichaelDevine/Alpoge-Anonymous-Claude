import Proofs.CoreArithmetic.LinearRecurrenceNs130SumEq1576
import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceEqPart5
import Proofs.LinearRecurrence.LinearRecurrenceNs130SeparableEventuallyIrred
import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrence88

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_17428 : IsSeparableNatDegEventuallyPred := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := core_arithmetic_exists_lem_422 hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.prime_tot_deg_iff_lem hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => linear_recurrence_eq_lem_600 hφ hf hc' hc⟩, hb.convex_measure_eq_lem_1568, fun d u hu =>
    ⟨separable_eventually_lem hk hφ hf hu, fun T => ⟨nat_deg_lt_lem_42 hk u T, nat_deg_eq_lem_136 hk u T, hb.linear_recurrence_eq_of_separable_lem_4 hk hφ hf hu⟩⟩⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
