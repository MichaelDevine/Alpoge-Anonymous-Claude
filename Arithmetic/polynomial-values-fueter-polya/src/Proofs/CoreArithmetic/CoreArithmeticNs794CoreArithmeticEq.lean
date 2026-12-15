import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs794
open Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_3682 : CoreArithmeticNs794 := by
  intro A d n S σ _ _ Z w y e p m f IsCombinatoricsGraphLePred42 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h_le_hyp_15198 E hE)

theorem core_arithmetic_eq_lem_3274 : IsCoreArithmeticEqPred1458 := fun _ _ => core_arithmetic_eq_lem_3682

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs794
