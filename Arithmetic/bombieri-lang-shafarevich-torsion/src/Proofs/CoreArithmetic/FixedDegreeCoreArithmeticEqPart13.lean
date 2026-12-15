import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_10758 : IsCoreArithmeticEqPred1258 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 d b
  have h := ((witt_subspace_eq_of_mvpoly_poly_lem_350 d).2.2 (coreArithmeticDef_1626 d) (witt_subspace_eq_of_mvpoly_poly_lem_350 d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end Arithmetic2.FixedDegree
