import Proofs.WittSubspace.FixedDegreePrimeSuppSum
import Proofs.CoreArithmetic.FixedDegreeSumEq38
import Proofs.WittSubspace.FixedDegreeSpanWittCoeffLt
import Proofs.WittSubspace.FixedDegreeWittSubspaceEqPart6
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart3

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_lem_1814 (diagonal : IsPrimeSuppSumLePred) (quotient : IsWittPrimeCoeffNeZeroPred4)
    (monomial : IsWittSubspaceEqPred232) (norm_sum_exists_of_diff_on_diff_lem : IsWittSubspaceEqPred748) : IsWittPrimeCoeffNeZeroPred12 :=
  norm_sum_exists_of_diff_on_diff_lem diagonal (monomial quotient)

theorem core_arithmetic_eq_lem_13552 : IsWittPrimeCoeffNeZeroPred12 :=
  core_arithmetic_prop_lem_1814 core_arithmetic_le_lem_1966 witt_subspace_eq_lem_1982 witt_subspace_eq_lem_1830 supp_exists_lem_14

end Arithmetic2.FixedDegree
