import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_13922 : IsCoreArithmeticEqPred700 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 d b b' h
  exact ((witt_subspace_eq_of_mvpoly_poly_lem_350 d).1.1.iterate (9 ^ 3)) h

end Arithmetic2.FixedDegree
