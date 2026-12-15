import Proofs.WittSubspace.WittSubspaceNs2FinPlaceFinrankPart2
import Proofs.CoreArithmetic.WittSubspaceNs2PrimeAbsEq
import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart5
import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart8
import Proofs.CoreArithmetic.WittSubspaceNs2MatrixLinearMatrix
import Proofs.CoreArithmetic.WittSubspaceNs2AbsExistsPred108

namespace Arithmetic2.Parshin.WittSubspaceNs2

theorem core_arithmetic_eq_lem_7124 (c : CoreArithmeticNs3662.LinearRecurrenceNs64) (v : Val.CoreArithmeticNs134) (d : IsDerivSumExistsPred4) : IsMvpolyPolyExistsPred52 → IsFinPlaceFinrankExistsPred10 :=
  have p := prime_abs_eq_lem
  have m := core_arithmetic_eq_lem_8514 p
  have k := core_arithmetic_eq_lem_19216 c p v v.matrix_linear_ne_of_mvpoly_poly_lem m.pole
  have r := ArtinGaloisNs1750 c p
  witt_subspace_prop_lem_574 p (matrix_linear_eq_lem_10296 (witt_subspace_eq_lem_1670 p m.split (card_lt_lem_56 d)) m.polynomial_rings_le_lem_78 m.coords) k.form
    (witt_subspace_prop_lem_484 p m k.form (card_eq_lem_498 p) (witt_subspace_eq_lem_664 p k (CombinatoricsGraphNs554 c k.eq)) (witt_subspace_eq_lem_2236 p m (witt_subspace_prop_lem_996 p v k.form
      (core_arithmetic_eq_lem_3212 v m.pole (core_arithmetic_eq_lem_19860 p v (artin_galois_eq_lem_6504 v)) (matrix_linear_lt_lem_384 v k.form) (WittSubspaceNs226 p r))
      (matrix_linear_prop_lem_2556 p k.form (core_arithmetic_eq_lem_21576 v) (core_arithmetic_lt_lem_78 v (artin_galois_eq_lem_6504 v)) (combinatorics_graph_exists_lem_218 v) (matrix_linear_lt_lem_226 v))
      (matrix_linear_eq_lem_11150 v r k.form (matrix_linear_lt_lem_178 v)))) (witt_subspace_eq_lem_1258 p (fin_place_eq_lem_20 p)))

end Arithmetic2.Parshin.WittSubspaceNs2
