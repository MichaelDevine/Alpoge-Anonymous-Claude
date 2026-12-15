import Proofs.CoreArithmetic.LogCotangentAbsLe2052
import Proofs.CoreArithmetic.AbelianSettingCoreArithmeticEqPart5
import Proofs.ArtinGalois.LogCotangentPolynomialRingsNe
import Proofs.AbelianHeights.LogCotangentAbelianHeightsLe
import Proofs.ArtinGalois.LogCotangentMvpolyPoly296
import Proofs.AbelianHeights.LogCotangentValAbelianHeightsMvpoly
import Proofs.PolynomialRings.LogCotangentMatrixLinear604
import Proofs.AbelianHeights.LogCotangentBoundsArtinGaloisLe
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart17
import Proofs.AbelianHeights.AbelianSettingPolynomialRingsLe

namespace Arithmetic2.CoreArithmeticNs1306.LogCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent

theorem core_arithmetic_eq_lem_7894 : IsMvpolyPolyCardLePred26 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) :=
  abelian_heights_eq_lem_1778 (artin_galois_eq_lem_10588 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) matrixProdDef matrix_linear_eq_lem_4332) _ _ _ (abs_le_lem_2052 2 3)
    (abs_le_lem_2052 3 4) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_226 _ _ (abs_le_lem_2052 2 3).1 (core_arithmetic_eq_lem_14920 2) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 2 3) (core_arithmetic_eq_lem_14920 2)))
    (abelian_heights_eq_lem_410 _ _ (abs_le_lem_2052 1 2) (core_arithmetic_eq_lem_14920 1))

theorem core_arithmetic_eq_lem_4460 : CosetsUniform (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst)) :=
  polynomial_rings_eq_lem_2980 _ core_arithmetic_eq_lem_7894

end Arithmetic2.CoreArithmeticNs1306.LogCotangent

namespace AbelianSetting

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent

theorem core_arithmetic_eq_lem_326 : OffCosetsWith (Arithmetic2.V.EffectiveForm.jump^[5] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[5] vojtaConst)) :=
  abelian_heights_eq_lem_2806 schemes_curves_eq_lem_958 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) _ _ (abs_le_lem_2052 4 5)
    (polynomial_rings_eq_lem_2948 _ _ (abs_le_lem_2052 1 4) (abelian_heights_eq_lem_2312 _ _ (core_arithmetic_eq_lem_17380 1))) core_arithmetic_eq_lem_7894

theorem core_arithmetic_eq_lem_7724 : AdditionLawsExist :=
  abelian_heights_eq_lem_576 schemes_curves_eq_lem_958 mvpoly_poly_eq_lem_598 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612)

end AbelianSetting
