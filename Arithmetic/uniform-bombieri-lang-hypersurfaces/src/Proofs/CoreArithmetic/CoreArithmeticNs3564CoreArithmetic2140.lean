import Proofs.ArtinGalois.CoreArithmeticNs3564AbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEqPart5
import Proofs.MatrixLinear.CoreArithmeticNs3564MatrixDetEq
import Proofs.AbelianHeights.CoreArithmeticNs3564LogHeightLe
import Proofs.AbelianHeights.CoreArithmeticNs3564Integral
import Proofs.AbelianHeights.CoreArithmeticNs3564NormLe400
import Proofs.AbelianHeights.CoreArithmeticNs3564AbelianHeightsEq
import Proofs.AbelianHeights.CoreArithmeticNs3564LinIndepNe
import Proofs.AbelianHeights.CoreArithmeticNs3564AbelianHeights434
import Proofs.TensorLiouville.CoreArithmeticNs3564EuclidFinrankSubmodule
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEqPart6
import Proofs.AbelianHeights.CoreArithmeticNs3564MvpolyPolySupp
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEq
import Proofs.AbelianHeights.CoreArithmeticNs3564MatrixZmodMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs3564CoeffMemPoly
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs336AbelianHeightsLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs3564AbsLt184
import Proofs.CoreArithmetic.CoreArithmeticNs3564WittSubspaceLe
import Proofs.CoreArithmetic.AbelianHeightsNs550CoreArithmetic1414
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEqPart4
import Proofs.WittSubspace.AbelianHeightsNs550PolynomialRings14
import Proofs.AbelianHeights.AbelianHeightsNs550PolynomialRings962
import Proofs.WittSubspace.AbelianHeightsNs550WittSubspaceLe
import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights318
import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeightsEqPart2
import Proofs.WittSubspace.AbelianHeightsNs550WittSubspaceEq
import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeightsEqPart3
import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights524
import Proofs.AbelianHeights.AbelianHeightsNs550LogNormLe

namespace Corollaries.CoreArithmeticNs3564

open AbcStatement

theorem core_arithmetic_prop_lem_2140 (hU : IsAbelianHeightsExistsPred252) (h_subset_hyp_140 : IsSurjIffPred2) (h_step_hyp_44922 : PrimeProdZmodStruct)
    (hSP : IsNormNeZeroPred2) (val_fld_256 : IsMatrixPrimeCardExistsPred4) (hD : IsMatrixDetPrimeExistsPred4) :
    IsZmodEqPred26 := by
  have h_finrank_le_hyp_28 : AbelianHeightsNs540 := abelian_heights_eq_lem_2596
  have h_eq_hyp_6388 : IsExpNormAbsNeZeroPred := abelian_heights_eq_lem_356
  have h_step_hyp_39702 : IsNormEqZeroPred := abelian_heights_eq_lem_1364 hU h_subset_hyp_140 hSP h_finrank_le_hyp_28 h_eq_hyp_6388
  have hDL : IsMvpolyPolyFinrankExistsPred42 :=
    AbelianHeightsNs550.core_arithmetic_prop_lem_1414 AbelianHeightsNs550.finrank_ne_zero_lem_4
      AbelianHeightsNs550.supp_coeff_abs_le_lem
      AbelianHeightsNs550.witt_subspace_eq_lem_1352
      AbelianHeightsNs550.abelian_heights_eq_lem_1372
      AbelianHeightsNs550.abelian_heights_ne_zero_lem_266
      AbelianHeightsNs550.abelian_heights_eq_lem_1948
      AbelianHeightsNs550.witt_subspace_eq_lem_254
      AbelianHeightsNs550.abelian_heights_eq_lem_2996
      AbelianHeightsNs550.log_norm_le_lem_14
      AbelianHeightsNs550.finrank_le_lem_340
      h_subset_hyp_140 hSP h_eq_hyp_6388 abelian_heights_eq_lem_2980 h_step_hyp_39702
  have hAF : IsMatrixPrimeNormLePred2 :=
    core_arithmetic_eq_lem_1972 combinatorics_graph_eq_lem_3406 core_arithmetic_eq_lem_19318 (abelian_heights_exists_lem_78 h_finrank_le_hyp_28) combinatorics_graph_eq_lem_1786
  have hLE : IsFinrankMatrixPrimeLePred2 :=
    abelian_heights_eq_lem_2042 h_finrank_le_hyp_28 hSP hDL (abelian_heights_eq_lem_254 h_eq_hyp_6388 hDL)
      (core_arithmetic_eq_lem_11752 tensor_liouville_eq_lem_946 h_finrank_le_hyp_28) (core_arithmetic_eq_lem_22102 abelian_heights_eq_lem_2030 hDL) hAF core_arithmetic_eq_lem_13006
  exact abelian_heights_le_lem_950 (core_arithmetic_eq_lem_20992 hU h_subset_hyp_140 h_step_hyp_44922 (zmod_ne_zero_lem_132 val_fld_256 hD)) hLE
    matrix_linear_eq_lem_8316

end Corollaries.CoreArithmeticNs3564
