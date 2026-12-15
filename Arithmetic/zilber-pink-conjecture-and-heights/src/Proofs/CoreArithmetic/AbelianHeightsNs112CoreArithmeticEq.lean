import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.AbelianHeightsNs112
open PlacedTensorLiouville Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_23452 : IsCoreArithmeticEqPred3042 := by
  intro A d y R g hF hI
  exact ⟨hF.matrix_linear_eq_lem_120 g, PlacedTensorLiouville.Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, d.convex_measure_eq_lem_2552 g hF⟩

theorem core_arithmetic_eq_lem_12358 : IsCoreArithmeticLePred218 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.convex_measure_eq_lem_1554 (k : ℝ≥0) 0 y
  rw [PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_lem_2798] at h
  rw [h, NNReal.coe_natCast]

theorem core_arithmetic_eq_lem_19314 : IsCoreArithmeticEqPred3046 := fun _ _ => core_arithmetic_eq_lem_23452

theorem core_arithmetic_eq_lem_17398 : IsCoreArithmeticEqPred1188 := fun _ _ => core_arithmetic_eq_lem_12358

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.AbelianHeightsNs112
