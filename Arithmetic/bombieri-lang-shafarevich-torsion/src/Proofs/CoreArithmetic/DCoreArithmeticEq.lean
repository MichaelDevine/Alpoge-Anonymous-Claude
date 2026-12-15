import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.PolynomialRings.MatrixLinearNs1854CombinatoricsGraphNs812

namespace ProjectiveVarieties.D

theorem core_arithmetic_eq_lem_3702 : CoreArithmeticStruct316 → IsMvpolyPolyEqZeroPred36 := fun _ _ _ P h =>
  MatrixLinearNs1854.IsCoreArithmeticEqPred2 (Subring.closure {(2 : ℚ)⁻¹}) (Subring.subset_closure (Set.mem_singleton _)) P fun _ _ a b => h _ ⟨a, b⟩

end ProjectiveVarieties.D
