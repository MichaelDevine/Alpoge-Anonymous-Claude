import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart8
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart2
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart7
import Proofs.PolynomialRings.LogCotangentDivisorNeZero2
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart6
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart16
import Proofs.ArtinGalois.LogCotangentMvpolyPolySupp
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart20
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart4
import Proofs.ArtinGalois.AbelianSettingMatrixLinearLe
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEq
import Proofs.ArtinGalois.AbelianSettingSize

namespace AbelianSetting

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent

theorem core_arithmetic_eq_lem_34 (j : ℕ) (h : 2 < j := by norm_num) : IsMvpolyPolyLePred48 (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) :=
  polynomial_rings_eq_lem_484 core_arithmetic_eq_lem_22412 (polynomial_rings_eq_lem_3712 artin_galois_eq_lem_730 core_arithmetic_eq_lem_22412) _ _ (abs_le_lem_2052 2 j h) (core_arithmetic_eq_lem_14920 2)
    (polynomial_rings_eq_lem_2948 _ _ (abs_le_lem_2052 1 2) (abelian_heights_eq_lem_2312 _ _ (core_arithmetic_eq_lem_17380 1))) (artin_galois_eq_lem_4856 _ _ (abs_le_lem_2052 1 2) (core_arithmetic_eq_lem_14920 1))

theorem core_arithmetic_eq_lem_5348 : IsMvpolyPolyExistsPred144 (Arithmetic2.V.EffectiveForm.jump^[8] vojtaConst) :=
  artin_galois_eq_lem_5110 schemes_curves_eq_lem_958 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) core_arithmetic_eq_lem_16682 _ _ (abs_le_lem_2052 7 8)
    (core_arithmetic_eq_lem_34 7) core_arithmetic_prop_lem_1834

theorem core_arithmetic_eq_lem_8726 : IsMvpolyPolyExistsPred180 (Arithmetic2.V.EffectiveForm.jump^[8] vojtaConst) :=
  artin_galois_eq_lem_9796 schemes_curves_eq_lem_958 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) core_arithmetic_eq_lem_16682 core_arithmetic_eq_lem_6798
    core_arithmetic_eq_lem_3814 _ _ (abs_le_lem_2052 7 8) (core_arithmetic_eq_lem_34 7) core_arithmetic_prop_lem_2742.1

theorem core_arithmetic_eq_lem_7160 : IsMvpolyPolyClosedExistsPred2 (Arithmetic2.V.EffectiveForm.jump^[8] vojtaConst) :=
  artin_galois_eq_lem_9620 schemes_curves_eq_lem_958 mvpoly_poly_eq_lem_598 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) core_arithmetic_eq_lem_16682
    core_arithmetic_eq_lem_6798 core_arithmetic_eq_lem_3814 _ _ (abs_le_lem_2052 7 8) (core_arithmetic_eq_lem_34 7) core_arithmetic_prop_lem_2742.2

theorem core_arithmetic_eq_lem_4986 : IsMvpolyPolyExistsPred256 := artin_galois_eq_lem_7732 core_arithmetic_eq_lem_7724

end AbelianSetting

theorem Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_prop_lem_2230 :
    Corollaries.LogCotangent.IsMvpolyPolyEqPred112 (Arithmetic2.V.EffectiveForm.jump^[7] Arithmetic2.VojtaEffective.vojtaConst) :=
  Corollaries.LogCotangent.core_arithmetic_eq_lem_18610 _ _ (abs_le_lem_2052 6 7) core_arithmetic_prop_lem_528
