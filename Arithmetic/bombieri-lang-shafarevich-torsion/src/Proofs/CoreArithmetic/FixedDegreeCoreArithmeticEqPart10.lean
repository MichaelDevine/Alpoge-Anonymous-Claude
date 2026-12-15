import Proofs.MatrixLinear.FixedDegreeMatrixLinear1420
import Proofs.MatrixLinear.FixedDegreeGradedMvpolyPolyMono
import Proofs.WittSubspace.FixedDegreeLemmasWittSubspaceLemmas
import Proofs.WittSubspace.FixedDegreeCoeffEqZero
import Proofs.WittSubspace.FixedDegreeWittSubspaceMem
import Proofs.WittSubspace.FixedDegreePrime202
import Proofs.WittSubspace.FixedDegreeGradedSubmoduleWitt2
import Proofs.MatrixLinear.FixedDegreeSlopeSubmoduleWitt
import Proofs.WittSubspace.FixedDegreeWittSubspace236
import Proofs.WittSubspace.FixedDegreeGradedWittSubspace172
import Proofs.WittSubspace.FixedDegreeEvalWittSubspaceEq
import Proofs.PolynomialRings.FixedDegreeSumEq1752
import Proofs.WittSubspace.FixedDegreeWittSubspaceEqPart2

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_19386 : IsWittSubspaceEqPred686 := fun span sub _ inverse =>
  matrix_linear_prop_lem_1420 (matrix_linear_eq_lem_2784 span inverse) (coeff_eq_zero_lem_132 span sub)
    (witt_subspace_prop_lem_150 witt_subspace_eq_lem_3112 witt_subspace_eq_lem_170 witt_subspace_eq_lem_770
      matrix_linear_eq_lem_13938 span sub)
    (witt_subspace_lt_lem_192 span (witt_subspace_le_lem_520 span sub) (witt_exists_lem_2 span sub)
      (polynomial_rings_eq_lem_6544 span sub))
    witt_subspace_eq_lem_2452

end Arithmetic2.FixedDegree
