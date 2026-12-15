import Proofs.WittSubspace.EffectiveFormWittSubspaceNs284
import Proofs.WittSubspace.EffectiveFormWittSubspaceNs56
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart3
import Proofs.PolynomialRings.EffectiveFormPolynomialRings802
import Proofs.WittSubspace.EffectiveFormWittCoeffEq
import Proofs.CoreArithmetic.EffectiveFormMatrixSuppEq
import Proofs.MatrixLinear.EffectiveFormReductionTotDegLe
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart2
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpoly
import Proofs.PolynomialRings.EffectiveFormCoeffLeMvpoly
import Proofs.PolynomialRings.EffectiveFormLawsWittSubspaceMvpoly
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart4
import Proofs.WittSubspace.EffectiveFormWittSubspaceEqPart3
import Proofs.WittSubspace.EffectiveFormWittSubspaceMvpolyPart2
import Proofs.WittSubspace.EffectiveFormDegreesPolynomialRingsEq
import Proofs.PolynomialRings.EffectiveFormOneVariablePolynomialRings882
import Proofs.PolynomialRings.EffectiveFormPolyPoly
import Proofs.MatrixLinear.EffectiveFormTaylorPolyDerivPoly
import Proofs.WittSubspace.EffectiveFormWittCoeffEqZero
import Proofs.WittSubspace.EffectiveFormWittSubspace122
import Proofs.WittSubspace.EffectiveFormLocalWittSubspace380
import Proofs.WittSubspace.EffectiveFormMvpolyPolyLe
import Proofs.WittSubspace.EffectiveFormDegreesWittSubspaceMem
import Proofs.WittSubspace.EffectiveFormFinrankExists10
import Proofs.WittSubspace.EffectiveFormWittSubspaceMvpoly
import Proofs.WittSubspace.EffectiveFormLogHeightLe
import Proofs.PolynomialRings.EffectiveFormDiscrAbsLe
import Proofs.WittSubspace.EffectiveFormWeightsWitt6
import Proofs.WittSubspace.EffectiveFormPolyCoeffSum
import Proofs.WittSubspace.EffectiveFormLevelOnePolynomialRingsEq
import Proofs.WittSubspace.EffectiveFormPoly112
import Proofs.WittSubspace.EffectiveFormWittEq238
import Proofs.WittSubspace.EffectiveFormClear
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic3714
import Proofs.WittSubspace.PolynomialRingsNs52DiscrAbsLe
import Proofs.PolynomialRings.PolynomialRingsNs52MonomialPolynomialRingsEq
import Proofs.MatrixLinear.PolynomialRingsNs52AbsLe1902
import Proofs.CoreArithmetic.PolynomialRingsNs52WittSubspaceEq
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326
import Proofs.WittSubspace.WittSubspaceNs60LawsPolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2
import Proofs.CoreArithmetic.VCoreArithmeticEqPart4

namespace Arithmetic2.CurveReduction.EffectiveForm
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  witt_subspace_eq_of_mvpoly_poly_lem_350 := core_arithmetic_eq_lem_4820
  house := WittSubspaceNs60.finrank_lt_lem_84
  core_arithmetic_eq_lem_14920 := core_arithmetic_eq_lem_17390
  finrank_lt_lem_48 := WittSubspaceNs60.finrank_lt_lem_48 WittSubspaceNs60.finrank_lt_lem_84 WittSubspaceNs60.witt_subspace_eq_lem_3122
  denominator := WittSubspaceNs60.witt_subspace_eq_lem_226 WittSubspaceNs60.finrank_lt_lem_84
  dual := prime_eq_lem_178
  wide := PolynomialRingsNs52.witt_subspace_eq_lem_1614
  specialize := PolynomialRingsNs52.exp_tot_deg_le_lem
  val_fld_1182 := PolynomialRingsNs52.matrix_linear_eq_lem_722
  merge := PolynomialRingsNs52.witt_subspace_eq_lem_392
  power := polynomial_rings_eq_lem_7230
  extract := abs_eq_lem_182
  root := witt_subspace_eq_lem_3038
  val_fld_756 := coeff_nat_deg_sum_lt_lem_2
  determinant := poly_exists_lem
  val_fld_6096 := mvpoly_poly_eq_lem_1490
  transfer := polynomial_rings_eq_lem_2042
  abs_sum_le_of_matrix_det_lem := mvpoly_poly_abs_eq_lem_44
  step := polynomial_rings_eq_lem_6618
  artin_galois_eq_lem_7100 := polynomial_rings_eq_lem_5746
  combinatorics_graph_eq_lem_238 := witt_subspace_eq_lem_3366
  projection := witt_subspace_eq_lem_446
  components := witt_subspace_eq_lem_1530
  simple := polynomial_rings_eq_lem_6988
  reduced := polynomial_rings_ne_zero_lem_70
  core_arithmetic_eq_lem_24118 := matrix_linear_eq_lem_10118
  retraction := (witt_subspace_prop_of_deg_lem_2 witt_subspace_eq_lem_2324 poly_eq_lem_306 witt_subspace_eq_lem_2096 witt_subspace_eq_lem_1540 mvpoly_poly_coeff_lt_lem_6 witt_subspace_le_lem_464)
  one := witt_subspace_ne_zero_lem_42
  zero := witt_subspace_eq_lem_2716
  normal := witt_subspace_eq_lem_2498
  kill := witt_subspace_eq_lem_2266
  algebra := witt_subspace_eq_lem_646
  diagonal := finrank_exists_lem_10
  integral := witt_subspace_eq_lem_2630
  point := witt_subspace_eq_lem_3250

theorem core_arithmetic_prop_lem_2836 :
    IsMvpolyPolyInfPlaceLePred4 (jump^[7] (baseBound E.constantZero blockSize)) :=
  witt_subspace_prop_lem_808 core_arithmetic_prop_lem_2590 (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1
    (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).2

theorem core_arithmetic_prop_lem_724 :
    WittSubspaceNs284 (jump^[8] (baseBound E.constantZero blockSize)) :=
  witt_subspace_prop_lem_264 core_arithmetic_prop_lem_2590 (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1
    (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).2

theorem core_arithmetic_prop_lem_1684 :
    Arithmetic2.CurveReduction.IsMvpolyPolyInfPlaceExistsPred2 :=
  polynomial_rings_eq_lem_6612 WittSubspaceNs60.finrank_lt_lem_84 _ (witt_subspace_prop_lem_260 core_arithmetic_eq_lem_4820
    (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1 7 0).2.1 core_arithmetic_prop_lem_2836

end Arithmetic2.CurveReduction.EffectiveForm
