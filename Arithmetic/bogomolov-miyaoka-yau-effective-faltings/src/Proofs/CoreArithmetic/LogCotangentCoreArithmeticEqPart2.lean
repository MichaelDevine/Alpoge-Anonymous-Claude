import Proofs.CoreArithmetic.LogCotangentAbsLe2052
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.LogCotangentSpecialise
import Proofs.SchemesCurves.LogCotangentMvpolyPolyCard
import Proofs.ArtinGalois.LogCotangentBoundsArtinGaloisLe
import Proofs.ArtinGalois.LogCotangentMatrixLinearIff
import Proofs.WittSubspace.LogCotangentWittSubspace658
import Proofs.MatrixLinear.LogCotangentMatrixLinearMem
import Proofs.ArtinGalois.LogCotangentMatrixDetNe
import Proofs.WittSubspace.LogCotangentPolynomialRingsLt
import Proofs.WittSubspace.LogCotangentValuesArtinGalois278
import Proofs.ArtinGalois.LogCotangentValuesArtinGaloisMem
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart10
import Proofs.PolynomialRings.LogCotangentSumEq1888
import Proofs.WittSubspace.LogCotangentWittSubspaceEq
import Proofs.MatrixLinear.LogCotangentMatrixLinearMemPart2
import Proofs.PolynomialRings.LogCotangentCoreArithmeticEqPart2

namespace Arithmetic2.CoreArithmeticNs1306.LogCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent

theorem core_arithmetic_eq_lem_21910 : MvpolyPolyStruct230 (Arithmetic2.V.EffectiveForm.jump^[2] vojtaConst) :=
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := Arithmetic2.CoreArithmeticNs1306.GeneratedCotangent.core_arithmetic_eq_lem_7556 vojtaConst fun _ => le_rfl
  schemes_curves_eq_lem_3234 _ _ (abs_le_lem_2052 1 2) (core_arithmetic_eq_lem_14920 1) (PolynomialRingsNs10.artin_galois_eq_lem_1552 _ _ (core_arithmetic_eq_lem_17380 1) witt_subspace_eq_of_mvpoly_poly_lem_350.1 witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.1)

theorem core_arithmetic_lt_lem_810 (j : ℕ) (h : 4 < j) : IsMvpolyPolyEqPred30 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  witt_subspace_eq_lem_602 _ _ (abs_le_lem_2052 4 j h) (core_arithmetic_eq_lem_14920 4) (artin_galois_eq_lem_5602 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (witt_subspace_eq_lem_2640 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (matrix_linear_eq_lem_6258 _ _ _ (abs_le_lem_2052 2 3) (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 2) core_arithmetic_eq_lem_21910 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2)))

theorem core_arithmetic_eq_lem_4946 (j : ℕ) (h : 4 < j) : IsMvpolyPolyNeZeroPred50 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  witt_subspace_eq_lem_1782 _ _ (abs_le_lem_2052 4 j h) (core_arithmetic_eq_lem_14920 4) (artin_galois_eq_lem_5602 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (witt_subspace_eq_lem_2640 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (artin_galois_eq_lem_8846 _ _ _ (abs_le_lem_2052 2 3) (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 2) core_arithmetic_eq_lem_21910 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2)))

theorem core_arithmetic_prop_lem_2742 : IsMvpolyPolyEqPred10 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst)) ∧
    IsMvpolyPolyEqPred44 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst)) :=
  core_arithmetic_eq_lem_1808 _ _ (abs_le_lem_2052 6 7) (core_arithmetic_eq_lem_14920 6) (combinatorics_graph_eq_lem_1068 _ _ (abs_le_lem_2052 1 6) (core_arithmetic_eq_lem_14920 1))
    (artin_galois_eq_lem_1392 core_arithmetic_eq_lem_22412 _ _ (abs_le_lem_2052 1 6).1 (core_arithmetic_eq_lem_14920 1) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 1 6) (core_arithmetic_eq_lem_14920 1)))
    (core_arithmetic_lt_lem_810 6 (by norm_num)) (core_arithmetic_eq_lem_4946 6 (by norm_num))
    (artin_galois_eq_lem_4502 _ _ (abs_le_lem_2052 5 6) (core_arithmetic_eq_lem_14920 5) (witt_subspace_eq_lem_2640 _ _ (abs_le_lem_2052 1 5) (core_arithmetic_eq_lem_14920 1))
      (core_arithmetic_eq_lem_4946 5 (by norm_num)))
    (polynomial_rings_eq_zero_lem_388 matrix_linear_eq_lem_7490 _ _ (artin_galois_eq_lem_3190 vojtaConst _
      ⟨core_arithmetic_eq_lem_9540, fun b => core_arithmetic_eq_lem_9540.core_arithmetic_le_lem_2706 4 2 b⟩
      Arithmetic2.CoreArithmeticNs1306.GeneratedCotangent.core_arithmetic_eq_lem_7556 Field.polynomial_rings_eq_lem_4634 Arithmetic2.VojtaEffective.core_arithmetic_eq_lem_15724))

theorem core_arithmetic_prop_lem_1834 :
    IsDiscrFinrankLogExistsPred20 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst)) :=
  witt_subspace_eq_lem_1850 (polynomial_rings_eq_zero_lem_50 artin_galois_eq_lem_730 core_arithmetic_eq_lem_22412) _ _ _ (abs_le_lem_2052 5 6) (abs_le_lem_2052 6 7) (core_arithmetic_eq_lem_14920 5)
    (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 5 6) (core_arithmetic_eq_lem_14920 5))
    (polynomial_rings_eq_lem_1618 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 1 5).1 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 1 5) (core_arithmetic_eq_lem_14920 1)))
    (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 5) (core_arithmetic_eq_lem_14920 1)) (core_arithmetic_eq_lem_7424 5 (by norm_num))
    (witt_subspace_eq_lem_2490 _ _ (abs_le_lem_2052 1 5) (core_arithmetic_eq_lem_14920 1)) (combinatorics_graph_eq_lem_1068 _ _ (abs_le_lem_2052 1 5) (core_arithmetic_eq_lem_14920 1))
    (core_arithmetic_lt_lem_810 5 (by norm_num))

theorem core_arithmetic_eq_lem_3814 : MvpolyPolyStruct224 := matrix_linear_eq_lem_12744 core_arithmetic_eq_lem_22412

end Arithmetic2.CoreArithmeticNs1306.LogCotangent
