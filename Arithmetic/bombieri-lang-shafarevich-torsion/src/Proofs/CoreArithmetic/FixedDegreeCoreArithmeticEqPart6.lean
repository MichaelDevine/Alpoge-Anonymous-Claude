import Proofs.WittSubspace.FixedDegreeLemmasWittSubspaceLe
import Proofs.WittSubspace.FixedDegreeSumEq90
import Proofs.WittSubspace.FixedDegreeGradedMatrixLinearNs130Part2
import Proofs.WittSubspace.FixedDegreeTruncatedMatrixLinearClosure
import Proofs.WittSubspace.FixedDegreeWittTeichmullerCoeff
import Proofs.WittSubspace.FixedDegreeGradedMatrixLinearNs130
import Proofs.WittSubspace.FixedDegreeCoeffLeWitt

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_21308 : IsWittSubspaceEqPred1500 := fun span sub lin =>
  witt_subspace_prop_lem_862 span
    (witt_subspace_eq_lem_1896 span lin (witt_subspace_le_lem_390 sub) (witt_subspace_eq_lem_2110 span sub (coeff_abs_eq_zero_lem_4 span sub)))
    (witt_subspace_eq_lem_490 span sub) (witt_subspace_eq_lem_656 span sub)

end Arithmetic2.FixedDegree
