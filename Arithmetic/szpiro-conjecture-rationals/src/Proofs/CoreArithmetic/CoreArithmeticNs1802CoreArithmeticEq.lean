import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs1802
open Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_18688 : CoreArithmeticNs1802 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.convex_measure_prop_lem_1608 P hP).zmod_eq_lem_226 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.zmod_eq_lem_226 E a g hU

theorem core_arithmetic_eq_lem_14522 : IsCoreArithmeticEqPred2936 := fun _ _ => core_arithmetic_eq_lem_18688

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs1802
