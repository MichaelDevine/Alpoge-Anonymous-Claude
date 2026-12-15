import Proofs.CoreArithmetic.LogCotangentAbsLe2052
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart7
import Proofs.SchemesCurves.LogCotangentMvpolyPolyCard
import Proofs.PolynomialRings.PolynomialRingsNs1676PolynomialRingsEqPart3
import Proofs.PolynomialRings.LogCotangentTotDegLe
import Proofs.PolynomialRings.LogCotangentArtinGalois2062
import Proofs.PolynomialRings.LogCotangentPolynomialRings664
import Proofs.ArtinGalois.LogCotangentCoeffEqMvpoly
import Proofs.MatrixLinear.LogCotangentMatrixLinearEqPart3
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart21
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart22
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart3
import Proofs.ArtinGalois.LogCotangentArtinGaloisPoly
import Proofs.LinearRecurrence.LogCotangentLinearRecurrenceLe
import Proofs.PolynomialRings.LogCotangentPolynomialRingsIff
import Proofs.PolynomialRings.LogCotangentPolynomialRingsExists
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart5
import Proofs.LinearRecurrence.LogCotangentConjugateCoeffNatDeg
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEq

namespace Arithmetic2.CoreArithmeticNs1306.LogCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent

theorem matrix_linear_eq_lem_6808 (j : ℕ) (h : 0 < j) : PolynomialRingsNs10.PolynomialRingsNs292 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := Arithmetic2.CoreArithmeticNs1306.GeneratedCotangent.core_arithmetic_eq_lem_7556 vojtaConst fun _ => le_rfl
  PolynomialRingsNs10.artin_galois_eq_lem_1552 _ _ (core_arithmetic_eq_lem_17380 j h) witt_subspace_eq_of_mvpoly_poly_lem_350.1 witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.1

theorem core_arithmetic_eq_lem_20794 : IsMvpolyPolyCardExistsPred28 (Arithmetic2.V.EffectiveForm.jump^[3] vojtaConst) :=
  matrix_linear_eq_lem_13058 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) (matrix_linear_eq_lem_6808 2 (by norm_num)) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2))

theorem core_arithmetic_eq_lem_20580 : IsPolyFinrankExistsPred (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst) :=
  artin_galois_eq_lem_9410 polynomial_rings_eq_lem_5018 polynomial_rings_eq_lem_7156 abs_eq_lem_544 _ _ (abs_le_lem_2052 6 7) (core_arithmetic_eq_lem_14920 6)
    (polynomial_rings_eq_lem_6380 artin_galois_eq_lem_1202 matrix_linear_eq_lem_12446 artin_galois_eq_lem_730 polynomial_rings_eq_lem_5018 _ _ (abs_le_lem_2052 1 6)
      (polynomial_rings_le_lem_1264 artin_galois_eq_lem_1202 _ _ (core_arithmetic_eq_lem_17380 1)))
    (polynomial_rings_eq_lem_6556 _ _ _ (abs_le_lem_2052 4 5) (abs_le_lem_2052 5 6) (core_arithmetic_eq_lem_14920 4) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 4 5) (core_arithmetic_eq_lem_14920 4))
      (polynomial_rings_eq_lem_4096 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1)) (polynomial_rings_eq_lem_1716 _ _ (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 3) core_arithmetic_eq_lem_20794))
    (polynomial_rings_eq_lem_740 _ _ (abs_le_lem_2052 1 6) (core_arithmetic_eq_lem_14920 1)) (artin_galois_le_lem_3242 _ _ (abs_le_lem_2052 1 6)) (polynomial_rings_eq_lem_1716 _ _ (abs_le_lem_2052 3 6) (core_arithmetic_eq_lem_14920 3) core_arithmetic_eq_lem_20794)
    (polynomial_rings_eq_lem_2564 _ _ (abs_le_lem_2052 3 6) (core_arithmetic_eq_lem_14920 3) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 3))
      (artin_galois_eq_lem_6512 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2))) core_arithmetic_eq_lem_20794)

theorem core_arithmetic_eq_lem_17862 : IsPolyNeZeroPred2 (Arithmetic2.V.EffectiveForm.jump^[7] vojtaConst) :=
  polynomial_rings_iff_lem_206 matrix_linear_eq_lem_8852 artin_galois_eq_lem_4428 _ _ _ (abs_le_lem_2052 4 5) (abs_le_lem_2052 5 7) (core_arithmetic_eq_lem_14920 4)
    (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 4 5) (core_arithmetic_eq_lem_14920 4)) (schemes_curves_eq_lem_3234 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1) (matrix_linear_eq_lem_6808 1 (by norm_num)))
    (polynomial_rings_eq_lem_1716 _ _ (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 3) core_arithmetic_eq_lem_20794) (polynomial_rings_eq_lem_4096 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (linear_recurrence_eq_lem_374 _ _ (abs_le_lem_2052 1 4))

theorem core_arithmetic_eq_lem_11490 : IsMvpolyPolyEqPred106 (Arithmetic2.V.EffectiveForm.jump^[10] vojtaConst) :=
  core_arithmetic_eq_lem_22184 _ _ _ (abs_le_lem_2052 8 9) (abs_le_lem_2052 9 10) (core_arithmetic_eq_lem_14920 8) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 8 9) (core_arithmetic_eq_lem_14920 8))
    (polynomial_rings_eq_lem_1618 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 1 8).1 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 1 8) (core_arithmetic_eq_lem_14920 1)))
    (polynomial_rings_eq_lem_4096 _ _ (abs_le_lem_2052 1 8) (core_arithmetic_eq_lem_14920 1))
    (polynomial_rings_eq_lem_4804 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 3 8) (core_arithmetic_eq_lem_14920 3)
      (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 3) (core_arithmetic_eq_lem_14920 1))
      (polynomial_rings_eq_lem_4780 matrix_linear_eq_lem_4332 matrix_linear_eq_lem_8852 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2))) core_arithmetic_eq_lem_20794)
    (linear_recurrence_eq_lem_428 _ _ (abs_le_lem_2052 7 8) core_arithmetic_eq_lem_20580 core_arithmetic_eq_lem_17862)
    (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 8) (core_arithmetic_eq_lem_14920 1)) (core_arithmetic_eq_lem_7424 8 (by norm_num))
    (witt_subspace_eq_lem_2490 _ _ (abs_le_lem_2052 1 8) (core_arithmetic_eq_lem_14920 1)) (core_arithmetic_eq_lem_2240 _ _ (abs_le_lem_2052 1 8))

end Arithmetic2.CoreArithmeticNs1306.LogCotangent
