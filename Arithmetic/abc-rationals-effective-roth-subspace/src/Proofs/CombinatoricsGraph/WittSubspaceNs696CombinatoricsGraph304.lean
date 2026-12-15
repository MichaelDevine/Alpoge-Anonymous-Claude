import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmetic3848
import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmetic3992
import Proofs.CoreArithmetic.CoreArithmeticNs190ComputableEq276
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart9
import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearEq
import Proofs.WittSubspace.WittSubspaceNs696IdealNormIdealPart3
import Proofs.MatrixLinear.WittSubspaceNs696DetEq246
import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearMatrix
import Proofs.CoreArithmetic.WittSubspaceNs696SumLe1092
import Proofs.WittSubspace.WittSubspaceNs696FieldWittSubspaceMatrix
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceLePart3
import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmetic3804
import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmeticEq
import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmetic3714
import Proofs.PolynomialRings.WittSubspaceNs696PolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceNs696DegreesWittSubspaceMem
import Proofs.MatrixLinear.MatrixLinearCopyNsCopyTotDegSumPart2
import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmeticLePart2
import Proofs.WittSubspace.WittSubspaceNs696IdealMemFin
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceLePart4
import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinear812
import Proofs.CombinatoricsGraph.WittSubspaceNs696ProdLe82
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceLePart2
import Proofs.WittSubspace.WittSubspaceNs696LogHeightLog
import Proofs.MatrixLinear.WittSubspaceNs696SumEqMatrix
import Proofs.WittSubspace.WittSubspaceNs696ExpLeInf
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs696PrimeSpectrumFin
import Proofs.CombinatoricsGraph.WittSubspaceNs696DiscrDiscrAbsLe
import Proofs.WittSubspace.WittSubspaceNs696HeightWittSubspace1062
import Proofs.MatrixLinear.WittSubspaceNs696AdmissibleMatrixLinear836
import Proofs.MatrixLinear.WittSubspaceNs696CombinatoricsGraph610
import Proofs.WittSubspace.WittSubspaceNs696InfPlaceAbs
import Proofs.WittSubspace.WittSubspaceNs696ExtensionInfPlaceProd
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceEqPart3
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs696LogSum4
import Proofs.WittSubspace.WittSubspaceNs696WittSubspace116
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceLt
import Proofs.WittSubspace.WittSubspaceNs696LogLePred78
import Proofs.WittSubspace.WittSubspaceNs696InfPlaceLe
import Proofs.CoreArithmetic.WittSubspaceNs696InjEq504
import Proofs.CoreArithmetic.WittSubspaceNs696ConstantsComputableEq434
import Proofs.CombinatoricsGraph.WittSubspaceNs696CombinatoricsGraphNe
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceEqPart2
import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearMem
import Proofs.WittSubspace.WittSubspaceNs696GradingWittSubspaceExists
import Proofs.WittSubspace.WittSubspaceNs696WittSubspace524
import Proofs.CoreArithmetic.WittSubspaceNs696PolynomialRings1092
import Proofs.WittSubspace.WittSubspaceNs696SubWittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs696MainWittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart9
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart3

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open Arithmetic2.E

def combinatoricsGraphDef_304 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30
    (kappa29 (kappa31 IsCoreArithmeticLePred344 MatrixLinearNs2016.wittSubspaceDef_782)
    kappa28)

def combinatoricsGraphDef_546 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := wittSubspaceDef_384 combinatoricsGraphDef_304

def combinatoricsGraphDef_206 (n R d t : ℕ) : ℕ :=
  max (polynomialRingsDef_700 combinatoricsGraphDef_304 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d =>
      d) kappa36 n R d t) (wittSubspaceDef_554 n)

theorem combinatorics_graph_eq_lem_5130 : IsWittMatrixDetNeZeroPred :=
  matrix_linear_eq_lem_5086 witt_subspace_eq_lem_3264 witt_subspace_lt_lem_20 witt_subspace_lt_lem_172
      core_arithmetic_eq_lem_3414
  artin_galois_eq_lem_564 witt_subspace_eq_lem_2874 witt_subspace_eq_lem_2942

theorem combinatorics_graph_eq_lem_4882 : IsInfPlaceFinPlaceFinrankNeZeroPred4 kappa28 :=
  witt_subspace_le_lem_28 _ _ _ witt_subspace_eq_lem_352
    (witt_subspace_le_lem_580 (witt_subspace_le_lem_1208 inf_place_discr_le_of_finrank_lem witt_subspace_le_lem_650)
      core_arithmetic_lt_lem_366)
    (combinatorics_graph_prop_lem_1662 matrix_linear_exists_lem_1012 combinatorics_graph_eq_lem_6162 witt_subspace_eq_lem_912) core_arithmetic_eq_lem_20204
        core_arithmetic_exists_lem_654 witt_subspace_le_lem_650

theorem combinatorics_graph_eq_lem_6266 : IsInfPlaceFinPlaceFinrankLePred6 (kappa33 kappa32) :=
  witt_subspace_prop_lem_440 abs_eq_lem_998 witt_subspace_eq_lem_2674

theorem combinatorics_graph_eq_lem_654 : IsInfPlaceFinPlaceFinrankLePred14 kappa34 := discr_log_abs_le_lem_6 abs_eq_lem_998

theorem core_arithmetic_eq_lem_5498 : IsInfPlaceFinPlaceFinrankLePred (kappa35 kappa34) := witt_subspace_eq_lem_824 combinatorics_graph_eq_lem_654

section

theorem combinatorics_graph_eq_lem_3376 : IsWittMatrixDetNeZeroPred24 :=
  witt_subspace_eq_lem_344 combinatorics_graph_eq_lem_5130 matrix_linear_eq_lem_6594 core_arithmetic_lt_lem_740 artin_galois_eq_lem_564

theorem combinatorics_graph_eq_lem_4234 : IsInfPlaceFinPlaceFinrankNeZeroPred combinatoricsGraphDef_304 :=
  polynomial_rings_prop_lem_1330 core_arithmetic_eq_lem_14276 MatrixLinearNs2016.core_arithmetic_eq_lem_16612
      core_arithmetic_le_lem_3774 polynomial_rings_le_lem_1314
      matrix_linear_eq_lem_2388
    discr_log_abs_le_lem_30 combinatorics_graph_eq_lem_4882 (combinatorics_graph_eq_lem_3376)
        matrix_linear_le_lem_730

theorem combinatorics_graph_eq_lem_2224 : IsInfPlaceFinPlaceFinrankNeZeroPred6 combinatoricsGraphDef_546 := discr_log_abs_le_lem_8 _ (combinatorics_graph_eq_lem_4234)

theorem combinatorics_graph_eq_lem_1178 : IsWittSubspaceLePred138 (polynomialRingsDef_700 combinatoricsGraphDef_546 kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) :=
  core_arithmetic_prop_lem_2054 (combinatorics_graph_eq_lem_2224) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654
      combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498
          matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem
    witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_834 : IsWittSubspaceExistsPred310 := fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_1178 n R d t hn⟩

theorem combinatorics_graph_eq_lem_566 : IsWittSubspaceLePred64 (coreArithmeticDef_312 combinatoricsGraphDef_546 kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36 coreArithmeticDef_1276) :=
  core_arithmetic_prop_lem_3820 (combinatorics_graph_eq_lem_2224) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654
      combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498
          matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem
    witt_subspace_eq_lem_1466 witt_subspace_eq_lem_274 combinatorics_graph_eq_lem_5488
    witt_subspace_eq_lem_3334 witt_subspace_eq_lem_3202 witt_subspace_eq_lem_3518

theorem combinatorics_graph_eq_lem_2342 : IsWittSubspaceExistsPred266 := fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_566 n R d t hn⟩

theorem combinatorics_graph_eq_lem_922 : IsWittSubspaceLePred174 (polynomialRingsDef_700 combinatoricsGraphDef_546 kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) wittSubspaceDef_816 :=
  witt_subspace_prop_lem_108 (combinatorics_graph_eq_lem_2224) witt_subspace_eq_lem_636 witt_subspace_eq_lem_1572 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654
      combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498
          matrix_linear_eq_lem_1216 finrank_lt_lem_110
    inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466 log_height_eq_lem_8

theorem combinatorics_graph_eq_lem_4432 : IsWittSubspaceExistsPred184 :=
  ⟨wittSubspaceDef_816, fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_922 n R d t hn⟩⟩

theorem combinatorics_graph_eq_lem_6334 : IsWittSubspaceLePred158 (polynomialRingsDef_700 combinatoricsGraphDef_304 kappa34
    (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) wittSubspaceDef_554 :=
  core_arithmetic_prop_lem_3538 (combinatorics_graph_eq_lem_4234) witt_subspace_eq_lem_3196 witt_subspace_eq_lem_2522 witt_subspace_eq_lem_2730
      combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148
          core_arithmetic_eq_lem_5498 matrix_linear_eq_lem_1216
    finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_320 : IsWittSubspaceExistsPred36 :=
  ⟨wittSubspaceDef_554, fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_6334 n R d t hn⟩⟩

theorem combinatorics_graph_eq_lem_316 : IsWittSubspaceLePred166 (combinatoricsGraphDef_206) :=
  core_arithmetic_eq_lem_17362 (combinatorics_graph_eq_lem_4234) witt_subspace_eq_lem_3196 witt_subspace_eq_lem_2522 witt_subspace_eq_lem_2730
      combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148
          core_arithmetic_eq_lem_5498 matrix_linear_eq_lem_1216
    finrank_lt_lem_110 inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466 log_height_eq_lem_8

theorem combinatorics_graph_eq_lem_1648 : IsWittSubspaceExistsPred54 := fun n R d t hn => ⟨_, combinatorics_graph_eq_lem_316 n R d t hn⟩

theorem combinatorics_graph_prop_lem_1108 : IsWittSubspaceLePred142 (kappa39 combinatoricsGraphDef_304 kappa34
    (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  core_arithmetic_prop_lem_1724 (combinatorics_graph_eq_lem_4234) witt_subspace_eq_lem_3196 combinatorics_graph_ne_zero_lem_130 witt_subspace_eq_lem_2730
      combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148
          core_arithmetic_eq_lem_5498 witt_subspace_eq_lem_1466
    matrix_linear_eq_lem_454

theorem combinatorics_graph_eq_lem_1708 : IsWittSubspaceExistsPred256 := fun n d t hn => ⟨_, combinatorics_graph_prop_lem_1108 n d t hn⟩

theorem combinatorics_graph_prop_lem_762 : IsWittSubspaceLePred118 (kappa40 (kappa39 combinatoricsGraphDef_304 kappa34 (kappa33
    kappa32) (kappa35 kappa34) kappa36)) :=
  core_arithmetic_prop_lem_3848 (combinatorics_graph_prop_lem_1108) witt_subspace_ne_zero_lem_250
      witt_subspace_eq_lem_112 witt_subspace_eq_lem_2378
    discr_log_eq_lem

theorem combinatorics_graph_eq_lem_2968 : IsWittSubspaceExistsPred150 := fun n d t hn => ⟨_, combinatorics_graph_prop_lem_762 n d t hn⟩

theorem combinatorics_graph_eq_lem_3562 : IsWittSubspaceLePred6 (wittSubspaceDef_622 (combinatoricsGraphDef_206) IsLogLePred78) :=
  core_arithmetic_prop_lem_3992 (combinatorics_graph_eq_lem_316) finrank_lt_lem_60 log_eq_lem_220
      inj_eq_lem_504 discr_log_eq_lem

theorem computable_eq_lem_712 : IsWittSubspaceExistsPred282 := fun n q d t hn => ⟨_, combinatorics_graph_eq_lem_3562 n q d t hn⟩

end

theorem computable_eq_lem_628 : Computable MatrixLinearNs2016.wittSubspaceDef_782 := CoreArithmeticNs190.computable_eq_lem_276 CoreArithmeticNs190.core_arithmetic_eq_lem_10444
    CoreArithmeticNs190.core_arithmetic_eq_lem_4956

theorem computable_prop_lem_152 : Computable (kappa31 IsCoreArithmeticLePred344
    MatrixLinearNs2016.wittSubspaceDef_782) :=
  show Computable
      fun k => (IsCoreArithmeticLePred344 (MatrixLinearNs2016.wittSubspaceDef_782 k) + 1) *
        (MatrixLinearNs2016.wittSubspaceDef_782 k + 1) from
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (core_arithmetic_eq_lem_16116.to_comp.comp computable_eq_lem_628) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_628
        (computable_eq_lem_58 1))

theorem computable_eq_lem_990 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_eq_lem_46 (matrix_det_eq_zero_lem_2 Computable.fst (computable_eq_lem_16 Computable.fst (computable_eq_lem_58 1))) (computable_eq_lem_58 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_eq_lem_52 : Computable fun p : ℕ × ℕ × ℕ => kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    matrix_det_eq_zero_lem_2 (computable_eq_lem_58 6) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (computable_eq_lem_58 2))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (computable_eq_lem_58 1)) (computable_eq_lem_58 2)))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (computable_eq_lem_58 2)))

theorem combinatorics_graph_eq_of_computable_lem_20 :
    Computable fun p : ℕ × ℕ × ℕ => kappa33 kappa32 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem (computable_eq_lem_58 2) Computable.fst) Computable.fst) (computable_eq_lem Computable.fst (computable_eq_lem_58 2)))
      (matrix_det_eq_zero_lem_2 Computable.fst (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (Computable.snd.comp Computable.snd))
        (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (computable_eq_lem_58 1))))

theorem computable_eq_lem_354 : Computable fun p : ℕ × ℕ × ℕ => kappa35 kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * kappa34 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 Computable.fst computable_eq_lem_52)
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 16) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem (Computable.fst.comp Computable.snd) Computable.fst)
          (computable_eq_lem_58 1)))
        (computable_eq_lem (computable_eq_lem_58 2) Computable.fst)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (computable_eq_lem_58 3)))

theorem computable_eq_lem_642 : Computable fun p : ℕ × ℕ => IsLogLePred78 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_1294 (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)))) (computable_eq_lem Computable.snd
        (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 2)))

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

theorem combinatorics_graph_eq_of_computable_lem_6 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_304 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_eq_lem_1132 _ kappa28 computable_prop_lem_152 computable_eq_lem_1280

theorem combinatorics_graph_eq_of_computable_lem_4 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_546 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_986 (C := combinatoricsGraphDef_304) combinatorics_graph_eq_of_computable_lem_6 Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (computable_eq_lem_58 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (computable_eq_lem_58 1)))

theorem combinatorics_graph_eq_of_computable_lem_8 :
    Computable fun p : ℕ × ℕ × ℕ => kappa39 combinatoricsGraphDef_304 kappa34 (kappa33
        kappa32) (kappa35 kappa34) kappa36 p.1 p.2.1 p.2.2 :=
  combinatorics_graph_prop_of_computable_lem_4 (Cₛ := fun _ _ _ => 0) combinatorics_graph_eq_of_computable_lem_6 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20
      computable_eq_lem_354 (Computable.const 0) computable_eq_lem_662 Computable.fst
    (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem combinatorics_graph_eq_of_computable_lem_2 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_206 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (combinatorics_graph_prop_of_computable_lem_4 combinatorics_graph_eq_of_computable_lem_6 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354 computable_eq_lem_876
        computable_eq_lem_662 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_eq_lem_520.comp Computable.fst)

theorem combinatorics_graph_eq_lem_240 : IsComputableExistsPred50 :=
  combinatorics_graph_prop_of_computable_lem_10 combinatorics_graph_eq_of_computable_lem_4 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354
      computable_eq_lem_876 computable_eq_lem_662 (combinatorics_graph_eq_lem_2224) witt_subspace_eq_lem_636 witt_subspace_eq_lem_196
    witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728
        witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498 matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem
            witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_3674 : IsComputableExistsPred176 :=
  combinatorics_graph_prop_of_computable_lem_12 combinatorics_graph_eq_of_computable_lem_4 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354
      computable_eq_lem_876
      computable_eq_lem_662 computable_eq_lem_814 (combinatorics_graph_eq_lem_2224) witt_subspace_eq_lem_636
          witt_subspace_eq_lem_196
    witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728
        witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498 matrix_linear_eq_lem_2206 finrank_lt_lem_110 inf_place_exp_prod_le_lem
            witt_subspace_eq_lem_1466
    witt_subspace_eq_lem_274 combinatorics_graph_eq_lem_5488 witt_subspace_eq_lem_3334
        witt_subspace_eq_lem_3202
    witt_subspace_eq_lem_3518

theorem combinatorics_graph_eq_lem_3028 : IsComputableExistsPred98 :=
  witt_subspace_prop_of_computable_lem_2 combinatorics_graph_eq_of_computable_lem_4 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354
      computable_eq_lem_876 computable_eq_lem_662 (combinatorics_graph_eq_lem_2224) witt_subspace_eq_lem_636 witt_subspace_eq_lem_1572
    witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728
        witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498 matrix_linear_eq_lem_1216 finrank_lt_lem_110
            inf_place_exp_prod_le_lem witt_subspace_eq_lem_1466
    log_height_eq_lem_8

theorem combinatorics_graph_eq_lem_3484 : IsComputableExistsPred142 :=
  core_arithmetic_prop_of_computable_lem_10 combinatorics_graph_eq_of_computable_lem_6 computable_eq_lem_52 combinatorics_graph_eq_of_computable_lem_20 computable_eq_lem_354
      computable_eq_lem_876 computable_eq_lem_662 (combinatorics_graph_eq_lem_4234) witt_subspace_eq_lem_3196
    witt_subspace_eq_lem_2522 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_654 combinatorics_graph_eq_lem_6266 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4
        combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 core_arithmetic_eq_lem_5498 matrix_linear_eq_lem_1216
            finrank_lt_lem_110 inf_place_exp_prod_le_lem
    witt_subspace_eq_lem_1466

theorem combinatorics_graph_eq_lem_3828 : IsComputableExistsPred70 :=
  ⟨fun p => combinatoricsGraphDef_206 p.1 p.2.1 p.2.2.1 p.2.2.2, combinatorics_graph_eq_of_computable_lem_2, combinatorics_graph_eq_lem_316⟩

theorem combinatorics_graph_eq_lem_3256 : IsComputableExistsPred38 :=
  ⟨fun p => kappa39 combinatoricsGraphDef_304 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36 p.1 p.2.1 p.2.2, combinatorics_graph_eq_of_computable_lem_8, combinatorics_graph_prop_lem_1108⟩

theorem combinatorics_graph_eq_lem_5542 : IsComputableExistsPred88 :=
  ⟨fun p => kappa40 (kappa39 combinatoricsGraphDef_304 kappa34 (kappa33 kappa32) (kappa35
      kappa34)
      kappa36) p.1 p.2.1 p.2.2,
    mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_714 (C := kappa39 combinatoricsGraphDef_304 kappa34 (kappa33 kappa32) (kappa35
        kappa34) kappa36) (combinatorics_graph_eq_of_computable_lem_8) Computable.fst
        (Computable.fst.comp Computable.snd)
        (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_990 (computable_eq_lem_58 1))))
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) Computable.fst) Computable.fst),
    combinatorics_graph_prop_lem_762⟩

set_option maxHeartbeats 2000000 in
theorem combinatorics_graph_prop_of_computable_lem_8 {C_c : ℕ → ℕ → ℕ} (hP : InfPlaceFinPlaceStruct6 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    IsComputableExistsPred16 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => combinatoricsGraphDef_206 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_eq_lem_198 (C := combinatoricsGraphDef_206) combinatorics_graph_eq_of_computable_lem_2 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_eq_lem_58 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (computable_eq_lem_58 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_eq_lem_58 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (combinatoricsGraphDef_206 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => wittSubspaceDef_622 combinatoricsGraphDef_206 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold wittSubspaceDef_622; rfl
  exact ⟨_, hM', core_arithmetic_prop_lem_3992 combinatorics_graph_eq_lem_316 hP log_eq_lem_220 inj_eq_lem_504
      discr_log_eq_lem⟩

theorem combinatorics_graph_eq_lem_3324 : IsComputableExistsPred16 := combinatorics_graph_prop_of_computable_lem_8 finrank_lt_lem_60 computable_eq_lem_642

end

end ExplicitBounds.WittSubspaceNs696
