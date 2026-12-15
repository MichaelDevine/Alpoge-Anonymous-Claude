import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.MatrixLinear.CombinatoricsGraphNs6ContEq

set_option autoImplicit false
theorem ProjectiveVarieties.D.core_arithmetic_eq_lem_20976 : ProjectiveVarieties.D.CoreArithmeticStruct316 → ProjectiveVarieties.D.IsPolynomialRingsPropPred2 := fun _ _ _ _ _ _ _ φ _ n => (ProjectiveVarieties.D.CombinatoricsGraphNs6.spec φ n).elim fun _ h => ⟨_, _, h⟩
