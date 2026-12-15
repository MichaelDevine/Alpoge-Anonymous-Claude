import Proofs.CoreArithmetic.OneCoeffLePred8
import Proofs.WittSubspace.FlatInfPlaceSum
import Proofs.WittSubspace.FlatWittSubspace846
import Proofs.MatrixLinear.FlatMatrixLinearEq
import Proofs.ArtinGalois.FlatIdentityMvpolyPolyTot
import Proofs.WittSubspace.FlatDiscrAbsLe
import Proofs.WittSubspace.FlatCombinatoricsGraphLe
import Proofs.MatrixLinear.OneSuppSumMem
import Proofs.WittSubspace.OneInfPlaceLePart2
import Proofs.WittSubspace.OnePolyIdealIff
import Proofs.WittSubspace.OneInfPlaceLe
import Proofs.WittSubspace.OneWittSubspaceLe
import Proofs.WittSubspace.OneArtinGaloisNs1492
import Proofs.CoreArithmetic.OneCardEq546
import Proofs.CoreArithmetic.OneCoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmeticLePart2
import Proofs.CoreArithmetic.AllDegreesFormFinrankLt68
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNe

namespace Arithmetic2.Flat.One
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  line := finrank_le_lem_242
  extend := witt_subspace_eq_lem_2764
  first := matrix_linear_le_lem_1620
  second := artin_galois_eq_lem_2940
  values := witt_subspace_eq_lem_1332
  formula := witt_subspace_le_lem_936
  core_arithmetic_prop_lem_2326 := supp_sum_mem_lem_60
  base := witt_subspace_eq_lem_488
  finite := polynomial_rings_eq_lem_4570
  infinite := witt_subspace_eq_lem_3008
  sums := witt_subspace_eq_lem_2176
  cover := witt_subspace_eq_lem_1886
  slope := discr_finrank_log_eq_lem

theorem core_arithmetic_prop_lem_3302 (abelian_heights_prop_lem_146 : IsCoreArithmeticLePred244) (h : CoreArithmeticStruct50) (finrank_lt_lem_48 : CoreArithmeticNs6.IsWittSubspaceEqPred338) :
    SlopeOneExplicit :=
  core_arithmetic_prop_of_coeff_lem core_arithmetic_le_lem_4190 (core_arithmetic_eq_lem_22690 h core_arithmetic_prop_lem_2590 finrank_lt_lem_48 matrix_linear_eq_lem_11342 core_arithmetic_eq_lem_23668 witt_subspace_ne_zero_lem_8
    (WittSubspaceNs82.CoreArithmeticNs156.computable_eq_lem_776 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.CoreArithmeticNs3914.coreArithmeticDef_50; omega) 2))) abelian_heights_prop_lem_146)

end Arithmetic2.Flat.One
