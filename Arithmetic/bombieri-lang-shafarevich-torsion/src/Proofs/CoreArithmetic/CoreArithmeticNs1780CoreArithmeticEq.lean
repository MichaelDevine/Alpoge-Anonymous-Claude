import Proofs.CoreArithmetic.CoreArithmeticNs1780CoreArithmeticEqPart2
import Proofs.PolynomialRings.DualMvpolyPoly890
import Proofs.WittSubspace.WittSubspacePointsNsPointsWittSubspaceNe
import Proofs.SchemesCurves.DualCubicSchemesCurvesEq
import Proofs.AbelianHeights.DualAbelianHeights46
import Proofs.ArtinGalois.DualArtinGalois184
import Proofs.MatrixLinear.DualMatrixLinearSurj
import Proofs.SchemesCurves.SchemesCurvesNs530SchemesCurvesEq
import Proofs.SchemesCurves.DualSchemesCurvesEqPart4
import Proofs.ArtinGalois.DualArtinGaloisLt
import Proofs.ArtinGalois.DualSumMem2018

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452

theorem core_arithmetic_eq_lem_16748 : IsArtinGaloisEqPred754 fun g n d => ack 28 (g + n + d + 5) :=
  abelian_heights_eq_lem_2388 core_arithmetic_eq_lem_7788 core_arithmetic_eq_lem_14966 core_arithmetic_eq_lem_548 core_arithmetic_eq_lem_21558 core_arithmetic_eq_lem_7342 abelian_heights_eq_lem_24 core_arithmetic_eq_lem_4494 combinatoricsGraphDef_658 core_arithmetic_eq_lem_8050 small _ _ _ _ _ _
    core_arithmetic_eq_lem_25788 (fun g n => ⟨witt_subspace_le_lem_176 g n, (((by decide : Even 8).mul_right _).mul_right _), dvd_mul_left _ _⟩)
    core_arithmetic_eq_lem_13626 core_arithmetic_eq_lem_23942 fun g n d => ⟨core_arithmetic_le_lem_3178 g n d, le_rfl⟩

theorem core_arithmetic_eq_lem_5326 : IsFinrankLePred60 :=
  abelian_heights_eq_lem_1350 core_arithmetic_eq_lem_19230 val_iff_lem_360 core_arithmetic_eq_lem_7962

theorem core_arithmetic_eq_lem_15100 : StableNeronHeightWith fun g n d => ack 28 (g + n + d + 5) :=
  (artin_galois_eq_lem_5832 core_arithmetic_eq_lem_14846 core_arithmetic_eq_lem_5326 _ core_arithmetic_eq_lem_16748).1

theorem core_arithmetic_eq_lem_3974 : IsFinrankLePred6 fun g n d => ack 28 (g + n + d + 5) :=
  (artin_galois_eq_lem_5832 core_arithmetic_eq_lem_14846 core_arithmetic_eq_lem_5326 _ core_arithmetic_eq_lem_16748).2

theorem core_arithmetic_eq_lem_16520 : AllVarietiesOccurInFamilies := abs_eq_lem_1080 core_arithmetic_eq_lem_14966 core_arithmetic_eq_lem_20080 core_arithmetic_eq_lem_8050 small _ _ core_arithmetic_eq_lem_25788

theorem core_arithmetic_eq_lem_878 : MatrixLinearNs2650 :=
  matrix_linear_eq_lem_8416 core_arithmetic_eq_lem_14966 core_arithmetic_eq_lem_548 core_arithmetic_eq_lem_7342 core_arithmetic_eq_lem_8050 small (artin_galois_eq_lem_9812 core_arithmetic_eq_lem_16476 core_arithmetic_eq_lem_5192 core_arithmetic_eq_lem_14966 core_arithmetic_eq_lem_21558 polynomial_rings_le_of_finrank_log_lem)
    core_arithmetic_eq_lem_5326 _ _ _ core_arithmetic_eq_lem_25788 core_arithmetic_eq_lem_3974

theorem core_arithmetic_eq_lem_13262 : IsArtinGaloisExistsPred536 :=
  artin_galois_eq_lem_7566 schemes_curves_eq_lem_1252 schemes_curves_eq_lem_3974 witt_subspace_eq_lem_1844 polynomial_rings_eq_lem_1828 artin_galois_eq_lem_4992 mvpoly_poly_eq_lem_1794 schemes_curves_eq_lem_4016

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780
