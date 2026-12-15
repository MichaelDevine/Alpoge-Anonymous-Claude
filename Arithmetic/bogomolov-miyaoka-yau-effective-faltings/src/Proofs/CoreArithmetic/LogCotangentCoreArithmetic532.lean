import Proofs.CoreArithmetic.LogCotangentCoreArithmetic2290
import Proofs.AbelianHeights.LogCotangentAbelianHeightsEq
import Proofs.AbelianHeights.LogCotangentWittSubspaceMvpoly
import Proofs.CoreArithmetic.LogCotangentInjInjStruct
import Proofs.PolynomialRings.LogCotangentArtinGaloisMem
import Proofs.ArtinGalois.LogCotangentMatrixLinear1436
import Proofs.MatrixLinear.LogCotangentPrimePrimePart2
import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart10
import Proofs.MatrixLinear.LogCotangentMvpolyPolyProd
import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart3
import Proofs.CoreArithmetic.LogCotangentCoreArithmeticLe
import Proofs.WittSubspace.LogCotangentMvpolyPolyFin
import Proofs.WittSubspace.LogCotangentPolynomialRingsEq
import Proofs.MatrixLinear.LogCotangentSubmoduleSumIff
import Proofs.ArtinGalois.LogCotangentCoreArithmeticNs230

namespace Arithmetic2.CoreArithmeticNs1306.LogCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.LogCotangent

def coreArithmeticDef_532 (g : ℕ) : ℕ := 3 * Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst (abelianHeightsDef_646 g)

def coreArithmeticDef_902 (g d : ℕ) : ℕ :=
  wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) (abelianHeightsDef_646 g) d +
    Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst (abelianHeightsDef_646 g) * abelianHeightsDef_646 g * d

theorem core_arithmetic_eq_lem_9978 : IsMvpolyPolyEqPred130 coreArithmeticDef_532 coreArithmeticDef_902 :=
  abelian_heights_eq_zero_lem_16 matrix_linear_eq_lem_7490 _ _ core_arithmetic_prop_lem_862

theorem core_arithmetic_eq_lem_21348 : IsMvpolyPolyExistsPred30 (fun g => coreArithmeticDef_532 (abelianHeightsDef_646 g) * abelianHeightsDef_646 g ^ 4)
    fun g d => coreArithmeticDef_902 (abelianHeightsDef_646 g) d + coreArithmeticDef_532 (abelianHeightsDef_646 g) * abelianHeightsDef_646 g ^ 5 * d :=
  abelian_heights_exists_lem_36 _ _ core_arithmetic_eq_lem_9978

theorem core_arithmetic_eq_lem_23562 : MvpolyPolyStruct138 :=
  polynomial_rings_eq_lem_2264 matrixProdDef mvpoly_poly_sum_exists_lem_4 (polynomial_rings_eq_lem_4740 core_arithmetic_eq_lem_19234) artin_galois_eq_lem_1004

theorem core_arithmetic_eq_lem_9972 : MvpolyPolyStruct102 := abs_eq_lem_1336 (witt_subspace_eq_lem_2348 core_arithmetic_eq_lem_18852)

theorem core_arithmetic_eq_lem_24372 : IsClosedIffPred :=
  artin_galois_eq_lem_10242 _ (matrix_linear_eq_lem_8784 (artin_galois_eq_lem_6642 polynomial_rings_eq_lem_6898) core_arithmetic_eq_lem_23562 matrix_linear_eq_lem_5972 mvpoly_poly_sum_exists_lem_4
    artin_galois_eq_lem_6666 core_arithmetic_eq_lem_9972) matrix_linear_eq_lem_7490

end Arithmetic2.CoreArithmeticNs1306.LogCotangent
