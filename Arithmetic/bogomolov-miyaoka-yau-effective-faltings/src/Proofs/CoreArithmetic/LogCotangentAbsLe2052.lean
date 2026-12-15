import Proofs.CoreArithmetic.LogCotangentCoreArithmetic532
import Proofs.ArtinGalois.LogCotangentArtinGaloisEq
import Proofs.MatrixLinear.LogCotangentLinIndep88
import Proofs.MatrixLinear.LogCotangentMatrixLinearLePart2
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticLePart2
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart7
import Proofs.PolynomialRings.LogCotangentMvpolyPolyEqPart4
import Proofs.ArtinGalois.LogCotangentWittSubspaceMvpoly
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEq
import Proofs.PolynomialRings.LogCotangentLinearSubmoduleSumIff
import Proofs.PolynomialRings.LogCotangentArtinGaloisEq
import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart4
import Proofs.PolynomialRings.LogCotangentFourCycleEndpoints
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart18
import Proofs.ArtinGalois.LogCotangentBoundsArtinGaloisLePart2
import Proofs.WittSubspace.LogCotangentAbelianHeightsLe
import Proofs.ArtinGalois.LogCotangentArtinGalois2314Part2
import Proofs.PolynomialRings.LogCotangentMvpolyPolyAbs

namespace Arithmetic2.CoreArithmeticNs1306.LogCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent

theorem abs_le_lem_2052 (i j : ℕ) (h : i < j := by norm_num) :
    CoreArithmeticNs78 1 (Arithmetic2.V.EffectiveForm.jump^[i] vojtaConst) (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  core_arithmetic_prop_lem_3844 h

theorem core_arithmetic_eq_lem_17380 (j : ℕ) (h : 0 < j := by norm_num) : CoreArithmeticNs78 1 vojtaConst (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) := by
  have := abs_le_lem_2052 0 j h
  rwa [Function.iterate_zero_apply] at this

theorem core_arithmetic_eq_lem_14920 (i : ℕ) (h : 0 < i := by norm_num) : PolynomialRingsNs54 (Arithmetic2.V.EffectiveForm.jump^[i] vojtaConst) :=
  core_arithmetic_eq_lem_19090 _ fun b => by
    have := (core_arithmetic_eq_lem_17380 i h).2 b
    rwa [Function.iterate_one] at this

theorem core_arithmetic_eq_lem_7424 (j : ℕ) (h : 3 < j) : IsPolynomialRingsEqPred1072 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  have measurableDef_6 := artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2)
  polynomial_rings_eq_lem_6886 matrix_linear_eq_lem_8852 mvpoly_poly_sum_exists_lem_4 _ _ (abs_le_lem_2052 3 j h) (core_arithmetic_eq_lem_14920 3) (polynomial_rings_eq_lem_4346 _ _ (abs_le_lem_2052 1 3) (core_arithmetic_eq_lem_14920 1))
    (polynomial_rings_eq_lem_4780 matrix_linear_eq_lem_4332 matrix_linear_eq_lem_8852 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) measurableDef_6)
    (artin_galois_eq_lem_6512 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) measurableDef_6) (polynomial_rings_eq_lem_5706 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2) measurableDef_6)

theorem core_arithmetic_prop_lem_528 :
    CosetListWith (Arithmetic2.V.EffectiveForm.jump^[6] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[6] vojtaConst)) :=
  artin_galois_eq_lem_5096 _ _ _ (abs_le_lem_2052 4 5) (abs_le_lem_2052 5 6) (core_arithmetic_eq_lem_14920 4) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 4 5) (core_arithmetic_eq_lem_14920 4))
    (polynomial_rings_eq_lem_1618 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 1 4).1 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1)))
    (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (polynomial_rings_eq_lem_4780 matrix_linear_eq_lem_4332 matrix_linear_eq_lem_8852 _ _ (abs_le_lem_2052 2 4) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2)))
    (core_arithmetic_eq_lem_7424 4 (by norm_num)) (artin_galois_eq_lem_4750 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1)) (witt_subspace_eq_lem_2490 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))

theorem computable_abs_eq_lem_2 (i : ℕ) : Computable (Arithmetic2.V.EffectiveForm.jump^[i] vojtaConst) ∧
    Computable₂ (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[i] vojtaConst)) :=
  open Corollaries.GeneratedCotangent in
  ⟨computable_prop_lem_100 linear_recurrence_eq_lem_118 Arithmetic2.VojtaEffective.computable_eq_lem_632.1 i,
    computable_eq_lem_654 (computable_prop_lem_100 linear_recurrence_eq_lem_118 Arithmetic2.VojtaEffective.computable_eq_lem_632.1 i)⟩

end Arithmetic2.CoreArithmeticNs1306.LogCotangent
