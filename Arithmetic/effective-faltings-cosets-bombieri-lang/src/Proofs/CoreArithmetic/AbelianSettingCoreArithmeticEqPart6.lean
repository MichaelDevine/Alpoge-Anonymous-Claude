import Proofs.CoreArithmetic.AbelianSettingCoreArithmeticEqPart7
import Proofs.CoreArithmetic.LogCotangentMatrixLinearEq
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart4
import Proofs.ArtinGalois.AbelianSettingArtinGalois3028
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart2
import Proofs.ArtinGalois.SchemesCurvesNs232ArtinGaloisEqPart2

namespace AbelianSetting

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent

theorem core_arithmetic_eq_lem_16268 : IsMvpolyPolyNeZeroPred32 (Arithmetic2.V.EffectiveForm.jump^[11] vojtaConst) :=
  artin_galois_eq_lem_1310 schemes_curves_eq_lem_958 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) core_arithmetic_eq_lem_16682 _ _ (abs_le_lem_2052 10 11)
    (core_arithmetic_eq_lem_34 10) core_arithmetic_eq_lem_11490

theorem core_arithmetic_eq_lem_6098 : IsFinrankClosedExistsPred (Arithmetic2.V.EffectiveForm.jump^[10] vojtaConst) :=
  artin_galois_eq_lem_7616 schemes_curves_eq_lem_958 mvpoly_poly_eq_lem_598 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) core_arithmetic_eq_lem_16682
    polynomial_rings_eq_lem_7396 _ core_arithmetic_eq_lem_11490

theorem SchemesCurvesNs232.core_arithmetic_prop_lem_3238 :
    SchemesCurvesNs232.IsClosedExistsPred4 (Arithmetic2.V.EffectiveForm.jump^[6] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[6] vojtaConst)) :=
  SchemesCurvesNs232.artin_galois_eq_lem_2734 core_arithmetic_eq_lem_8948 schemes_curves_eq_lem_958 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) core_arithmetic_eq_lem_16682
    artin_galois_eq_lem_730 SchemesCurvesNs232.core_arithmetic_eq_lem_17560 polynomial_rings_eq_lem_7396 _ _ core_arithmetic_prop_lem_528

end AbelianSetting

theorem Arithmetic2.CoreArithmeticNs1306.LogCotangent.core_arithmetic_prop_lem_2258 :
    Corollaries.LogCotangent.IsMvpolyPolyEqPred134 (Arithmetic2.V.EffectiveForm.jump^[11] Arithmetic2.VojtaEffective.vojtaConst) :=
  Corollaries.LogCotangent.core_arithmetic_eq_lem_22070 _ _ (abs_le_lem_2052 10 11) core_arithmetic_eq_lem_11490
