import Proofs.CoreArithmetic.Subspace2ComputableEqPred18
import Proofs.PolynomialRings.Subspace2Kappa29
import Proofs.CombinatoricsGraph.Subspace2CalculusComputableEq16
import Proofs.WittSubspace.Subspace2SubmoduleLePred16
import Proofs.CoreArithmetic.Subspace2CoreArithmetic3848
import Proofs.CoreArithmetic.Subspace2CoreArithmetic3992
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart6
import Proofs.CoreArithmetic.ConstantFamilyMonoAbsLe380
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326
import Proofs.CoreArithmetic.RothComputableEq724
import Proofs.MatrixLinear.Subspace2MatrixLinearEqPart2
import Proofs.WittSubspace.Subspace2IdealNormIdealPart3
import Proofs.MatrixLinear.Subspace2DetEq246
import Proofs.MatrixLinear.Subspace2MatrixLinearMatrix
import Proofs.CoreArithmetic.Subspace2ConstantsComputableEq478
import Proofs.CoreArithmetic.Subspace2SumLe1092
import Proofs.WittSubspace.Subspace2FieldWittMatrixWitt
import Proofs.WittSubspace.Subspace2ExpLe278
import Proofs.WittSubspace.Subspace2WittSubspaceLePart3
import Proofs.CombinatoricsGraph.Subspace2FieldProdLe18
import Proofs.CoreArithmetic.Subspace2CoreArithmetic3804
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart6
import Proofs.CoreArithmetic.Subspace2CoreArithmetic3714
import Proofs.PolynomialRings.Subspace2PolynomialRingsLe
import Proofs.WittSubspace.Subspace2DegreesWittSubspaceMem
import Proofs.MatrixLinear.MatrixLinearCopyNsCopyTotDegSum
import Proofs.CoreArithmetic.Subspace2CoreArithmeticLePart3
import Proofs.ArtinGalois.Subspace2WittEqPrime
import Proofs.WittSubspace.Subspace2FinrankAbsLe
import Proofs.WittSubspace.Subspace2IdealMemFin
import Proofs.WittSubspace.Subspace2WittSubspaceLePart8
import Proofs.MatrixLinear.Subspace2MatrixLinear812
import Proofs.CombinatoricsGraph.Subspace2ProdLe82
import Proofs.WittSubspace.Subspace2WittSubspaceLePart6
import Proofs.WittSubspace.Subspace2LogHeightLog
import Proofs.MatrixLinear.Subspace2SumEqMatrix
import Proofs.WittSubspace.Subspace2LogExpSqrt
import Proofs.WittSubspace.Subspace2ExpLeInfPart2
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart7
import Proofs.WittSubspace.Subspace2PrimeSpectrumFin
import Proofs.WittSubspace.Subspace2DiscrAbsLe
import Proofs.CombinatoricsGraph.Subspace2DiscrDiscrAbsLe
import Proofs.WittSubspace.Subspace2ExpLeInf
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphEqPart5
import Proofs.CombinatoricsGraph.Subspace2WittSubspaceEq
import Proofs.WittSubspace.Subspace2HeightWittSubspace1062
import Proofs.MatrixLinear.Subspace2ProdLe220
import Proofs.MatrixLinear.Subspace2AdmissibleMatrixLinear836
import Proofs.MatrixLinear.Subspace2CombinatoricsGraph610
import Proofs.WittSubspace.Subspace2FinPlaceLe
import Proofs.WittSubspace.Subspace2InfPlaceAbs
import Proofs.WittSubspace.Subspace2ExtensionInfPlaceProd
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart11
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart10
import Proofs.WittSubspace.Subspace2WittSubspaceLePart4
import Proofs.WittSubspace.Subspace2LogSum4
import Proofs.WittSubspace.Subspace2WittSubspace116
import Proofs.WittSubspace.Subspace2WittSubspaceLt
import Proofs.WittSubspace.Subspace2LogLePred78
import Proofs.WittSubspace.Subspace2InfPlaceLe
import Proofs.CoreArithmetic.Subspace2InjEq504
import Proofs.CoreArithmetic.Subspace2Kappa28
import Proofs.CoreArithmetic.Subspace2ConstantsComputableEq434
import Proofs.WittSubspace.Subspace2FinrankLogEq
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphNe
import Proofs.WittSubspace.Subspace2WittSubspaceEq
import Proofs.MatrixLinear.Subspace2MatrixLinearLePart2
import Proofs.WittSubspace.Subspace2GradingWittSubspaceExists
import Proofs.WittSubspace.Subspace2WittSubspaceStruct178
import Proofs.WittSubspace.Subspace2WittSubspace524
import Proofs.CoreArithmetic.Subspace2PolynomialRings1092
import Proofs.WittSubspace.Subspace2SubWittSubspaceMem
import Proofs.WittSubspace.Subspace2MainWittSubspaceMem
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart9

namespace Arithmetic2.Roth.Subspace2
open Arithmetic2.E

def kappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 constantZero blockSize) kappa28)

def combinatoricsGraphDef_302 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := wittSubspaceDef_384 kappa41

def combinatoricsGraphDef_218 (n R d t : ℕ) : ℕ :=
  max (polynomialRingsDef_700 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36 n R d t) (wittSubspaceDef_554 n)

theorem combinatorics_graph_eq_lem_1102 : IsWittMatrixDetNeZeroPred :=
  matrix_linear_eq_lem_3168 witt_subspace_eq_lem_3264 witt_subspace_lt_lem_20 witt_subspace_lt_lem_172 core_arithmetic_eq_lem_3414
  artin_galois_eq_lem_564 witt_subspace_eq_lem_2874 witt_subspace_eq_lem_2942

theorem combinatorics_graph_eq_lem_4882 : IsInfPlaceFinPlaceFinrankNeZeroPred4 kappa28 :=
  witt_subspace_le_lem_28 _ _ _ witt_subspace_eq_lem_352
    (witt_subspace_le_lem_580 (witt_subspace_le_lem_1208 inf_place_discr_le_of_finrank_lem witt_subspace_le_lem_650)
      core_arithmetic_lt_lem_366)
    (combinatorics_graph_prop_lem_1662 matrix_linear_exists_lem_1012 combinatorics_graph_eq_lem_6162 witt_subspace_eq_lem_912) core_arithmetic_eq_lem_20204 core_arithmetic_exists_lem_654 witt_subspace_le_lem_650

theorem combinatorics_graph_eq_lem_3422 : IsInfPlaceFinPlaceFinrankLePred8 (kappa33 kappa32) :=
  witt_subspace_prop_lem_440 abs_eq_lem_998 witt_subspace_eq_lem_2674

theorem combinatorics_graph_eq_lem_4042 : IsInfPlaceFinPlaceFinrankLePred2 kappa34 := discr_log_abs_le_lem_6 abs_eq_lem_998

theorem combinatorics_graph_eq_lem_5730 : IsInfPlaceFinPlaceFinrankLePred4 (kappa35 kappa34) := witt_subspace_eq_lem_824 combinatorics_graph_eq_lem_4042

section

theorem combinatorics_graph_eq_lem_5840 : IsWittMatrixDetNeZeroPred24 :=
  witt_subspace_eq_lem_344 combinatorics_graph_eq_lem_1102 matrix_linear_eq_lem_6594 core_arithmetic_lt_lem_740 artin_galois_eq_lem_564

theorem combinatorics_graph_eq_lem_1538 : IsInfPlaceFinPlaceFinrankNeZeroPred kappa41 :=
  polynomial_rings_prop_lem_1330 core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326 core_arithmetic_le_lem_3774 polynomial_rings_le_lem_1314 matrix_linear_eq_lem_2388
    discr_log_abs_le_lem_30 combinatorics_graph_eq_lem_4882 (combinatorics_graph_eq_lem_5840) matrix_linear_le_lem_730

theorem combinatorics_graph_eq_lem_2660 : IsInfPlaceFinPlaceFinrankNeZeroPred6 combinatoricsGraphDef_302 := discr_log_abs_le_lem_8 _ (combinatorics_graph_eq_lem_1538)

theorem combinatorics_graph_eq_lem_5816 : IsWittSubspaceLePred138 (polynomialRingsDef_700 combinatoricsGraphDef_302 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) :=
  core_arithmetic_prop_lem_2054 (combinatorics_graph_eq_lem_2660) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem
    witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_2122 : IsWittSubspaceExistsPred310 := fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_5816 n R d t hn⟩

theorem combinatorics_graph_eq_lem_722 : IsWittSubspaceLePred64 (coreArithmeticDef_312 combinatoricsGraphDef_302 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36 coreArithmeticDef_1276) :=
  core_arithmetic_prop_lem_3820 (combinatorics_graph_eq_lem_2660) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem
    witt_subspace_eq_lem_1466 witt_subspace_eq_lem_274 combinatorics_graph_eq_lem_5488
    witt_subspace_eq_lem_3334 witt_subspace_eq_lem_3202 witt_subspace_eq_lem_3518

theorem combinatorics_graph_eq_lem_1108 : IsWittSubspaceExistsPred266 := fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_722 n R d t hn⟩

theorem combinatorics_graph_eq_lem_1730 : IsWittSubspaceLePred174 (polynomialRingsDef_700 combinatoricsGraphDef_302 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) wittSubspaceDef_816 :=
  witt_subspace_prop_lem_108 (combinatorics_graph_eq_lem_2660) witt_subspace_eq_lem_636 witt_subspace_eq_lem_1572 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_1216 finrank_lt_lem_110
    inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466 log_height_eq_lem_8

theorem combinatorics_graph_eq_lem_6052 : IsWittSubspaceExistsPred184 :=
  ⟨wittSubspaceDef_816, fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_1730 n R d t hn⟩⟩

theorem combinatorics_graph_eq_lem_4172 : IsWittSubspaceLePred158 (polynomialRingsDef_700 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) wittSubspaceDef_554 :=
  core_arithmetic_prop_lem_3538 (combinatorics_graph_eq_lem_1538) witt_subspace_eq_lem_3196 witt_subspace_eq_lem_2522 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_1216
    finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_2918 : IsWittSubspaceExistsPred36 :=
  ⟨wittSubspaceDef_554, fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_4172 n R d t hn⟩⟩

theorem combinatorics_graph_eq_lem_2114 : IsWittSubspaceLePred166 (combinatoricsGraphDef_218) :=
  core_arithmetic_eq_lem_17362 (combinatorics_graph_eq_lem_1538) witt_subspace_eq_lem_3196 witt_subspace_eq_lem_2522 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_1216
    finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466 log_height_eq_lem_8

theorem combinatorics_graph_eq_lem_4652 : IsWittSubspaceExistsPred54 := fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_2114 n R d t hn⟩

theorem combinatorics_graph_eq_lem_4954 : IsWittSubspaceLePred142 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  core_arithmetic_prop_lem_1724 (combinatorics_graph_eq_lem_1538) witt_subspace_eq_lem_3196 combinatorics_graph_ne_zero_lem_130 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 witt_subspace_eq_lem_1466
    matrix_linear_eq_lem_454

theorem combinatorics_graph_eq_lem_6100 : IsWittSubspaceExistsPred256 := fun n d t hn => ⟨_, combinatorics_graph_eq_lem_4954 n d t hn⟩

theorem combinatorics_graph_eq_lem_5262 : IsWittSubspaceLePred118 (kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)) :=
  core_arithmetic_prop_lem_3848 (combinatorics_graph_eq_lem_4954) witt_subspace_ne_zero_lem_250 witt_subspace_eq_lem_112 witt_subspace_eq_lem_2378
    discr_log_eq_lem

theorem combinatorics_graph_eq_lem_5872 : IsWittSubspaceExistsPred150 := fun n d t hn => ⟨_, combinatorics_graph_eq_lem_5262 n d t hn⟩

theorem combinatorics_graph_eq_lem_5936 : IsWittSubspaceLePred6 (wittSubspaceDef_622 (combinatoricsGraphDef_218) IsLogLePred78) :=
  core_arithmetic_prop_lem_3992 (combinatorics_graph_eq_lem_2114) finrank_lt_lem_60 log_eq_lem_220 inj_eq_lem_504 discr_log_eq_lem

theorem computable_eq_lem_162 : IsWittSubspaceExistsPred282 := fun n q d t hn => ⟨_, combinatorics_graph_eq_lem_5936 n q d t hn⟩

end

theorem computable_eq_lem_628 : Computable blockSize := CoreArithmeticNs190.computable_eq_lem_276 CoreArithmeticNs190.core_arithmetic_eq_lem_10444 CoreArithmeticNs190.core_arithmetic_eq_lem_4956

theorem computable_eq_lem_820 : Computable (kappa31 constantZero blockSize) :=
  show Computable fun k => (constantZero (blockSize k) + 1) * (blockSize k + 1) from
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (Arithmetic2.Roth.computable_eq_lem_724.comp computable_eq_lem_628) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_628 (computable_eq_lem_58 1))

theorem computable_eq_lem_990 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_eq_lem_46 (matrix_det_eq_zero_lem_2 Computable.fst (computable_eq_lem_16 Computable.fst (computable_eq_lem_58 1))) (computable_eq_lem_58 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_eq_lem_52 : Computable fun p : ℕ × ℕ × ℕ => kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2 + 2)) from
    matrix_det_eq_zero_lem_2 (computable_eq_lem_58 6) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (computable_eq_lem_58 2))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (computable_eq_lem_58 1)) (computable_eq_lem_58 2)))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp Computable.snd))
        (computable_eq_lem_58 2)))

theorem combinatorics_graph_eq_of_computable_lem_20 :
    Computable fun p : ℕ × ℕ × ℕ => kappa33 kappa32 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 + 1)) from
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem (computable_eq_lem_58 2) Computable.fst) Computable.fst) (computable_eq_lem Computable.fst (computable_eq_lem_58 2)))
      (matrix_det_eq_zero_lem_2 Computable.fst (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (Computable.snd.comp Computable.snd))
        (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (computable_eq_lem_58 1))))

theorem computable_eq_lem_354 : Computable fun p : ℕ × ℕ × ℕ => kappa35 kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * kappa34 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 Computable.fst computable_eq_lem_52)
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem (Computable.fst.comp Computable.snd) Computable.fst) (computable_eq_lem_58 1)))
        (computable_eq_lem (computable_eq_lem_58 2) Computable.fst)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (computable_eq_lem_58 3)))

theorem computable_eq_lem_642 : Computable fun p : ℕ × ℕ => IsLogLePred78 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_1294 (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)))) (computable_eq_lem Computable.snd (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 2)))

theorem computable_eq_lem_662 : Computable kappa36 :=
  show Computable fun d : ℕ => 2 * d + 2 from mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) Computable.id) (computable_eq_lem_58 2)

theorem computable_eq_lem_814 : Computable coreArithmeticDef_1276 :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem (computable_eq_lem_1294 Computable.id) (computable_eq_lem_58 2)))
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_1294 Computable.id)) (computable_eq_lem Computable.id (computable_eq_lem_58 2)))
        (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 2)))

theorem computable_eq_lem_876 : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem combinatorics_graph_eq_of_computable_lem_12 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa41 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_eq_lem_1132 _ kappa28 computable_eq_lem_820 computable_eq_lem_1280

theorem combinatorics_graph_eq_of_computable_lem_10 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_302 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_986 (C := kappa41) combinatorics_graph_eq_of_computable_lem_12 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
        (computable_eq_lem_58 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_eq_lem_58 1)))

theorem combinatorics_graph_eq_of_computable_lem_16 :
    Computable fun p : ℕ × ℕ × ℕ => kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 p.1 p.2.1 p.2.2 :=
  combinatorics_graph_prop_of_computable_lem_4 (Cₛ := fun _ _ _ => 0) combinatorics_graph_eq_of_computable_lem_12 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 (Computable.const 0) computable_eq_lem_662 Computable.fst
    (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

theorem combinatorics_graph_eq_of_computable_lem_18 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_218 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (combinatorics_graph_prop_of_computable_lem_4 combinatorics_graph_eq_of_computable_lem_12 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 computable_eq_lem_876 computable_eq_lem_662 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_eq_lem_520.comp Computable.fst)


theorem combinatorics_graph_eq_lem_314 : IsComputableExistsPred50 :=
  combinatorics_graph_prop_of_computable_lem_10 combinatorics_graph_eq_of_computable_lem_10 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 computable_eq_lem_876 computable_eq_lem_662 (combinatorics_graph_eq_lem_2660) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196
    witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_6252 : IsComputableExistsPred176 :=
  combinatorics_graph_prop_of_computable_lem_12 combinatorics_graph_eq_of_computable_lem_10 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 computable_eq_lem_876 computable_eq_lem_662 computable_eq_lem_814 (combinatorics_graph_eq_lem_2660) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196
    witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466
    witt_subspace_eq_lem_274 combinatorics_graph_eq_lem_5488 witt_subspace_eq_lem_3334 witt_subspace_eq_lem_3202
    witt_subspace_eq_lem_3518

theorem combinatorics_graph_eq_lem_3878 : IsComputableExistsPred98 :=
  witt_subspace_prop_of_computable_lem_2 combinatorics_graph_eq_of_computable_lem_10 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 computable_eq_lem_876 computable_eq_lem_662 (combinatorics_graph_eq_lem_2660) witt_subspace_eq_lem_636 witt_subspace_eq_lem_1572
    witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_1216 finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466
    log_height_eq_lem_8

theorem combinatorics_graph_eq_lem_2308 : IsComputableExistsPred142 :=
  core_arithmetic_prop_of_computable_lem_10 combinatorics_graph_eq_of_computable_lem_12 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 computable_eq_lem_876 computable_eq_lem_662 (combinatorics_graph_eq_lem_1538) witt_subspace_eq_lem_3196
    witt_subspace_eq_lem_2522 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042 combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730 matrix_linear_eq_lem_1216 finrank_lt_lem_110 inf_place_exp_prod_le_lem
    witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_5804 : IsComputableExistsPred70 :=
  ⟨fun p => combinatoricsGraphDef_218 p.1 p.2.1 p.2.2.1 p.2.2.2, combinatorics_graph_eq_of_computable_lem_18, combinatorics_graph_eq_lem_2114⟩

theorem combinatorics_graph_eq_lem_6394 : IsComputableExistsPred38 :=
  ⟨fun p => kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 p.1 p.2.1 p.2.2, combinatorics_graph_eq_of_computable_lem_16, combinatorics_graph_eq_lem_4954⟩

theorem combinatorics_graph_eq_lem_5760 : IsComputableExistsPred88 :=
  ⟨fun p => kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) p.1 p.2.1 p.2.2,
    mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_714 (C := kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) (combinatorics_graph_eq_of_computable_lem_16) Computable.fst
        (Computable.fst.comp Computable.snd)
        (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_990 (computable_eq_lem_58 1))))
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) Computable.fst) Computable.fst),
    combinatorics_graph_eq_lem_5262⟩

set_option maxHeartbeats 2000000 in
theorem combinatorics_graph_prop_of_computable_lem_8 {C_c : ℕ → ℕ → ℕ} (hP : InfPlaceFinPlaceStruct6 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1 p.2) :
    IsComputableExistsPred16 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_218 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_eq_lem_198 (C := combinatoricsGraphDef_218) combinatorics_graph_eq_of_computable_lem_18 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_eq_lem_58 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp (Computable.snd.comp Computable.snd)) (computable_eq_lem_58 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_eq_lem_58 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (combinatoricsGraphDef_218 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1) :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => wittSubspaceDef_622 combinatoricsGraphDef_218 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold wittSubspaceDef_622; rfl
  exact ⟨_, hM', core_arithmetic_prop_lem_3992 combinatorics_graph_eq_lem_2114 hP log_eq_lem_220 inj_eq_lem_504 discr_log_eq_lem⟩

theorem combinatorics_graph_eq_lem_1766 : IsComputableExistsPred16 := combinatorics_graph_prop_of_computable_lem_8 finrank_lt_lem_60 computable_eq_lem_642

end

end Arithmetic2.Roth.Subspace2
