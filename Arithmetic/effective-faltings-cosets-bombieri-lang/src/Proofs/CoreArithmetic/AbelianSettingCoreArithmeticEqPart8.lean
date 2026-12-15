import Proofs.CoreArithmetic.LogCotangentCoreArithmeticEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs3600PolynomialRingsEq

namespace AbelianSetting

open Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent Arithmetic2.CoreArithmeticNs1306.LogCotangent

theorem core_arithmetic_eq_lem_3484 : OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  abelian_heights_eq_lem_2806 schemes_curves_eq_lem_958 (polynomial_rings_eq_lem_3988 core_arithmetic_eq_lem_5376 polynomial_rings_eq_lem_2242 matrix_linear_eq_lem_11612) _ _ (Arithmetic2.CoreArithmeticNs3600.core_arithmetic_eq_lem_14258 4 17)
    (polynomial_rings_eq_lem_2948 _ _ (abs_le_lem_2052 1 4) (abelian_heights_eq_lem_2312 _ _ (core_arithmetic_eq_lem_17380 1))) core_arithmetic_eq_lem_7894

end AbelianSetting

namespace Arithmetic2.CoreArithmeticNs1306.LogCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent

theorem core_arithmetic_eq_lem_6020 : CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5) :=
  artin_galois_eq_lem_5096 _ _ _ (abs_le_lem_2052 4 5) (Arithmetic2.CoreArithmeticNs3600.core_arithmetic_eq_lem_14258 5 18) (core_arithmetic_eq_lem_14920 4) (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 4 5) (core_arithmetic_eq_lem_14920 4))
    (polynomial_rings_eq_lem_1618 artin_galois_eq_lem_730 _ _ (abs_le_lem_2052 1 4).1 (polynomial_rings_eq_lem_3118 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1)))
    (polynomial_rings_eq_lem_5826 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))
    (polynomial_rings_eq_lem_4780 matrix_linear_eq_lem_4332 matrix_linear_eq_lem_8852 _ _ (abs_le_lem_2052 2 4) (core_arithmetic_eq_lem_14920 2) (artin_galois_eq_lem_10300 _ _ (abs_le_lem_2052 1 2)))
    (core_arithmetic_eq_lem_7424 4 (by norm_num)) (artin_galois_eq_lem_4750 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1)) (witt_subspace_eq_lem_2490 _ _ (abs_le_lem_2052 1 4) (core_arithmetic_eq_lem_14920 1))

end Arithmetic2.CoreArithmeticNs1306.LogCotangent
