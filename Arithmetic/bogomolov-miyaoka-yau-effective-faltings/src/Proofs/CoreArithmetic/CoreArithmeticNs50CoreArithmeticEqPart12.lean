import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticEqPart10
import Proofs.CoreArithmetic.MatrixLinearNs2012SumEq936
import Proofs.CoreArithmetic.MatrixLinearNs2012PolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs2012CoreArithmeticEqPart4
import Proofs.ArtinGalois.MatrixLinearNs2012IdealPrimeEq
import Proofs.CoreArithmetic.MatrixLinearNs2012CoreArithmeticMem
import Proofs.CoreArithmetic.MatrixLinearNs2012CoeffEqZero
import Proofs.CoreArithmetic.MatrixLinearNs2012CoreArithmeticEqPart3
import Proofs.ArtinGalois.MatrixLinearNs2012FinrankEq250
import Proofs.CoreArithmetic.MatrixLinearNs2012EqZero8
import Proofs.CoreArithmetic.MatrixLinearNs2012ConvexMeasureEq
import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisEq
import Proofs.CoreArithmetic.MatrixLinearNs2012Mono
import Proofs.CoreArithmetic.MatrixLinearNs2012PolynomialRingsLe
import Proofs.MatrixLinear.MatrixLinearNs2012MvpolyPolyLe
import Proofs.CombinatoricsGraph.MatrixLinearNs2012CombinatoricsGraphLe
import Proofs.MatrixLinear.MatrixLinearNs2012Submodule200
import Proofs.MatrixLinear.MatrixLinearNs2012MatrixLinearNe
import Proofs.ArtinGalois.MatrixLinearNs2012ArtinGaloisEq
import Proofs.ArtinGalois.MatrixLinearNs2012ArtinGaloisEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2012FinrankEqSubmodule
import Proofs.CombinatoricsGraph.MatrixLinearNs2012MatrixLinearExists
import Proofs.AbelianHeights.MatrixLinearNs2012Const
import Proofs.CoreArithmetic.MatrixLinearNs2012CoeffEq156
import Proofs.CoreArithmetic.MatrixLinearNs2012CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs2012MatrixLinearMem
import Proofs.TensorLiouville.MatrixLinearNs2012TensorLiouvilleEq
import Proofs.CoreArithmetic.MatrixLinearNs2012CardDvd
import Proofs.MatrixLinear.MatrixLinearNs2012TensorLiouvilleIff
import Proofs.CoreArithmetic.MatrixLinearNs2012CoreArithmeticEqPart2
import Proofs.ArtinGalois.MatrixLinearNs2012ConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs2012ConvexMeasureIff
import Proofs.MatrixLinear.MatrixLinearNs2012MatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs2012LogLe222
import Proofs.WittSubspace.MatrixLinearNs2012CoreArithmetic28
import Proofs.MatrixLinear.MatrixLinearNs2012MatrixLinearEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs2012Lt156

namespace Arithmetic2.CoreArithmeticNs50

theorem core_arithmetic_eq_lem_1106 (h : CoreArithmeticStruct424) : SmoothCurve.IsCoreArithmeticLtPred32 :=
  have c0 : SchemesCurvesNs522.SchemesCurvesStruct206 := ⟨h⟩
  have c1 : SchemesCurvesNs522.SchemesCurvesStruct130 := ⟨c0, SchemesCurvesNs522.core_arithmetic_eq_lem_22894 c0⟩
  have c2 : SchemesCurvesNs522.SchemesCurvesStruct290 := ⟨c1, SchemesCurvesNs522.witt_subspace_lt_lem_190 c1⟩
  have matrix_linear_eq_lem_12938 : SchemesCurvesNs522.SchemesCurvesStruct276 := ⟨c2, SchemesCurvesNs522.core_arithmetic_eq_lem_17592 c2⟩
  have combinatoricsGraphDef_634 : SchemesCurvesNs522.SchemesCurvesStruct90 := ⟨matrix_linear_eq_lem_12938, SchemesCurvesNs522.core_arithmetic_eq_lem_20670 matrix_linear_eq_lem_12938⟩
  have combinatoricsGraphDef_290 : SchemesCurvesNs522.SchemesCurvesStruct18 := ⟨combinatoricsGraphDef_634, SchemesCurvesNs522.schemes_curves_exists_lem_22 combinatoricsGraphDef_634⟩
  have polynomial_rings_prop_lem_1164 : SchemesCurvesNs522.SchemesCurvesStruct34 := ⟨combinatoricsGraphDef_290, SchemesCurvesNs522.sum_prod_eq_lem_152 combinatoricsGraphDef_290⟩
  have matrix_linear_prop_lem_1382 : SchemesCurvesNs522.SchemesCurvesStruct10 := ⟨polynomial_rings_prop_lem_1164, SchemesCurvesNs522.schemes_curves_eq_lem_382 polynomial_rings_prop_lem_1164⟩
  have matrix_linear_prop_lem_1058 : SchemesCurvesNs522.SchemesCurvesStruct144 := ⟨matrix_linear_prop_lem_1382, SchemesCurvesNs522.core_arithmetic_eq_lem_10402 matrix_linear_prop_lem_1382⟩
  have matrix_linear_eq_lem_12148 : SchemesCurvesNs522.WittSubspaceStruct58 := ⟨matrix_linear_prop_lem_1058, SchemesCurvesNs522.schemes_curves_prop_of_scheme_lem_234 matrix_linear_prop_lem_1058⟩
  have matrix_linear_le_lem_1420 : SchemesCurvesNs522.SchemesCurvesStruct52 := ⟨matrix_linear_eq_lem_12148, SchemesCurvesNs522.abelian_heights_eq_lem_896 matrix_linear_eq_lem_12148⟩
  have core_arithmetic_eq_lem_17624 : SchemesCurvesNs522.SchemesCurvesStruct84 := ⟨matrix_linear_le_lem_1420, SchemesCurvesNs522.schemes_curves_eq_lem_3768 matrix_linear_le_lem_1420⟩
  have h_le_hyp_14082 : SchemesCurvesNs522.SchemesCurvesStruct132 := ⟨core_arithmetic_eq_lem_17624, SchemesCurvesNs522.schemes_curves_exists_lem_182 core_arithmetic_eq_lem_17624⟩
  have h_eq_hyp_2200 : SchemesCurvesNs522.SchemesCurvesStruct76 := ⟨h_le_hyp_14082, SchemesCurvesNs522.schemes_curves_eq_lem_3820 h_le_hyp_14082⟩
  have h_step_hyp_60294 : SchemesCurvesNs522.SchemesCurvesStruct64 := ⟨h_eq_hyp_2200, SchemesCurvesNs522.schemes_curves_eq_lem_3828 h_eq_hyp_2200⟩
  have h_step_hyp_40888 : SchemesCurvesNs522.SchemesCurvesStruct74 := ⟨h_step_hyp_60294, SchemesCurvesNs522.schemes_curves_eq_lem_3000 h_step_hyp_60294⟩
  have h_step_hyp_22272 : SchemesCurvesNs522.SchemesCurvesStruct212 := ⟨h_step_hyp_40888, SchemesCurvesNs522.schemes_curves_eq_lem_2134 h_step_hyp_40888⟩
  have h_step_hyp_21560 : SchemesCurvesNs522.WittSubspaceStruct76 := ⟨h_step_hyp_22272, SchemesCurvesNs522.schemes_curves_eq_lem_3410 h_step_hyp_22272⟩
  have h_step_hyp_1872 : SchemesCurvesNs522.SchemesCurvesStruct100 := ⟨h_step_hyp_21560, SchemesCurvesNs522.artin_galois_eq_lem_3792 h_step_hyp_21560⟩
  have h_step_hyp_23100 : SchemesCurvesNs522.SchemesCurvesStruct184 := ⟨h_step_hyp_1872, SchemesCurvesNs522.schemes_curves_eq_lem_3810 h_step_hyp_1872⟩
  have h_step_hyp_53424 : SchemesCurvesNs522.SchemesCurvesStruct20 := ⟨h_step_hyp_23100, SchemesCurvesNs522.schemes_curves_eq_lem_2650 h_step_hyp_23100⟩
  have h_step_hyp_43526 : SchemesCurvesNs522.WittSubspaceStruct142 := ⟨h_step_hyp_53424, SchemesCurvesNs522.schemes_curves_eq_lem_2922 h_step_hyp_53424⟩
  have h0 : MatrixLinearNs2012.WittSubspaceStruct132 := ⟨h_step_hyp_43526⟩
  have h1 : MatrixLinearNs2012.WittSubspaceStruct330 := ⟨h0, MatrixLinearNs2012.core_arithmetic_eq_lem_11324 h0⟩
  have h2 : MatrixLinearNs2012.WittSubspaceStruct236 := ⟨h1, MatrixLinearNs2012.artin_galois_eq_lem_5026 h1⟩
  have h3 : MatrixLinearNs2012.WittSubspaceStruct166 := ⟨h2, MatrixLinearNs2012.core_arithmetic_eq_lem_646 h2⟩
  have h4 : MatrixLinearNs2012.WittSubspaceStruct52 := ⟨h3, MatrixLinearNs2012.matrix_linear_eq_lem_3720 h3⟩
  have h5 : MatrixLinearNs2012.WittSubspaceStruct60 := ⟨h4, MatrixLinearNs2012.core_arithmetic_exists_lem_458 h4⟩
  have core_arithmetic_eq_lem_23628 : MatrixLinearNs2012.WittSubspaceStruct192 := ⟨h5, MatrixLinearNs2012.matrix_linear_eq_lem_7976 h5⟩
  have h7 : MatrixLinearNs2012.WittSubspaceStruct20 := ⟨core_arithmetic_eq_lem_23628, MatrixLinearNs2012.core_arithmetic_eq_lem_16810 core_arithmetic_eq_lem_23628⟩
  have h_dvd_hyp_98 : MatrixLinearNs2012.WittSubspaceStruct12 := ⟨h7, MatrixLinearNs2012.core_arithmetic_eq_lem_16676 h7⟩
  have h_eq_hyp_32 : MatrixLinearNs2012.WittSubspaceStruct298 := ⟨h_dvd_hyp_98, MatrixLinearNs2012.abelian_heights_eq_of_computable_lem_6 h_dvd_hyp_98⟩
  have h_step_hyp_48100 : MatrixLinearNs2012.WittSubspaceStruct88 := ⟨h_eq_hyp_32, MatrixLinearNs2012.core_arithmetic_eq_lem_16700 h_eq_hyp_32⟩
  have h_step_hyp_13094 : MatrixLinearNs2012.WittSubspaceStruct36 := ⟨h_step_hyp_48100, MatrixLinearNs2012.coeff_abs_eq_lem_10 h_step_hyp_48100⟩
  have h12 : MatrixLinearNs2012.WittSubspaceStruct292 := ⟨h_step_hyp_13094, MatrixLinearNs2012.matrix_linear_eq_lem_10870 h_step_hyp_13094⟩
  have h13 : MatrixLinearNs2012.WittSubspaceStruct186 := ⟨h12, MatrixLinearNs2012.artin_galois_eq_lem_7012 h12⟩
  have h_step_hyp_27294 : MatrixLinearNs2012.WittSubspaceStruct32 := ⟨h13, MatrixLinearNs2012.combinatorics_graph_eq_lem_2876 h13⟩
  have h_norm_lt_hyp_10 : MatrixLinearNs2012.WittSubspaceStruct174 := ⟨h_step_hyp_27294, MatrixLinearNs2012.complex_analytic_prop_lem_44 h_step_hyp_27294⟩
  have h_norm_lt_hyp_22 : MatrixLinearNs2012.WittSubspaceStruct286 := ⟨h_norm_lt_hyp_10, MatrixLinearNs2012.core_arithmetic_eq_lem_16346 h_norm_lt_hyp_10⟩
  have h_le_hyp_4630 : MatrixLinearNs2012.WittSubspaceStruct58 := ⟨h_norm_lt_hyp_22, MatrixLinearNs2012.val_lt_lem_156 h_norm_lt_hyp_22⟩
  have h_step_hyp_41014 : MatrixLinearNs2012.WittSubspaceStruct170 := ⟨h_le_hyp_4630, MatrixLinearNs2012.abelian_heights_eq_lem_896 h_le_hyp_4630⟩
  have h_eq_hyp_1574 : MatrixLinearNs2012.WittSubspaceStruct248 := ⟨h_step_hyp_41014, MatrixLinearNs2012.artin_galois_prop_of_separable_lem_2 h_step_hyp_41014⟩
  have h_le_hyp_11598 : MatrixLinearNs2012.WittSubspaceStruct110 := ⟨h_eq_hyp_1574, MatrixLinearNs2012.artin_galois_eq_lem_7144 h_eq_hyp_1574⟩
  have h21 : MatrixLinearNs2012.WittSubspaceStruct102 := ⟨h_le_hyp_11598, MatrixLinearNs2012.tensor_liouville_eq_lem_592 h_le_hyp_11598⟩
  have h_step_hyp_13280 : MatrixLinearNs2012.WittSubspaceStruct82 := ⟨h21, MatrixLinearNs2012.matrix_linear_eq_lem_7700 h21⟩
  have h23 : MatrixLinearNs2012.WittSubspaceStruct144 := ⟨h_step_hyp_13280, MatrixLinearNs2012.artin_galois_eq_lem_4240 h_step_hyp_13280⟩
  have h_le_hyp_12202 : MatrixLinearNs2012.WittSubspaceStruct76 := ⟨h23, MatrixLinearNs2012.artin_galois_eq_lem_2884 h23⟩
  have h_le_hyp_6742 : MatrixLinearNs2012.WittSubspaceStruct318 := ⟨h_le_hyp_12202, MatrixLinearNs2012.artin_galois_eq_lem_3792 h_le_hyp_12202⟩
  have h_step_hyp_31432 : MatrixLinearNs2012.WittSubspaceStruct184 := ⟨h_le_hyp_6742, MatrixLinearNs2012.core_arithmetic_eq_lem_25600 h_le_hyp_6742⟩
  have h_eq_hyp_3496 : MatrixLinearNs2012.WittSubspaceStruct240 := ⟨h_step_hyp_31432, MatrixLinearNs2012.witt_subspace_eq_lem_1446 h_step_hyp_31432⟩
  have h_eq_hyp_7938 : MatrixLinearNs2012.WittSubspaceStruct90 := ⟨h_eq_hyp_3496, MatrixLinearNs2012.matrix_linear_ne_zero_lem_118 h_eq_hyp_3496⟩
  have h_step_hyp_53966 : MatrixLinearNs2012.WittSubspaceStruct188 := ⟨h_eq_hyp_7938, MatrixLinearNs2012.artin_galois_prop_lem_214 h_eq_hyp_7938⟩
  have h_le_hyp_10858 : MatrixLinearNs2012.WittSubspaceStruct218 := ⟨h_step_hyp_53966, MatrixLinearNs2012.core_arithmetic_ne_lem_156 h_step_hyp_53966⟩
  have h31 : MatrixLinearNs2012.WittSubspaceStruct256 := ⟨h_le_hyp_10858, MatrixLinearNs2012.log_ne_zero_lem_6 h_le_hyp_10858⟩
  have h32 : MatrixLinearNs2012.WittSubspaceStruct116 := ⟨h31, MatrixLinearNs2012.log_eq_lem_120 h31⟩
  have h_step_hyp_36580 : MatrixLinearNs2012.WittSubspaceStruct64 := ⟨h32, MatrixLinearNs2012.artin_galois_eq_lem_1662 h32⟩
  have complex_analytic_lt_lem_12 : MatrixLinearNs2012.WittSubspaceStruct262 := ⟨h_step_hyp_36580, MatrixLinearNs2012.witt_subspace_eq_lem_486 h_step_hyp_36580⟩
  have h_step_hyp_20874 : MatrixLinearNs2012.WittSubspaceStruct142 := ⟨complex_analytic_lt_lem_12, MatrixLinearNs2012.matrix_linear_exists_lem_434 complex_analytic_lt_lem_12⟩
  MatrixLinearNs2012.polynomial_rings_eq_lem_1062 h_step_hyp_20874

end Arithmetic2.CoreArithmeticNs50
