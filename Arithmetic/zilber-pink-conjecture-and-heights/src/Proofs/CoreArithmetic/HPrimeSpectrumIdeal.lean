import Proofs.CoreArithmetic.HCoreArithmeticEqPart5
import Proofs.AbelianHeights.PolynomialRingsNs1360MatrixLinear1552
import Proofs.MatrixLinear.MatrixLinearNs1442AbsSumLe
import Proofs.MatrixLinear.MatrixLinearNs1052ProdEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs812MatrixDetEq
import Proofs.MatrixLinear.MatrixLinearNs1412MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1612MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs394PolynomialRingsEq
import Proofs.AbelianHeights.AbelianHeightsNs296SubmoduleIffPred42

set_option autoImplicit false
namespace MixedShimuraBounds.H
open PureShimura MixedShimura PureShimuraBounds
theorem primeSpectrumIdealPrimeDef (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (lp : MatrixLinearNs806.IsMatrixLinearIffPred88) (d : IsAbsIffPred12) (tr : IsComplexAnalyticExistsPred34) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) (nu : AbelianHeightsNs16.CoreArithmeticNs938)
    (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (eq : ArtinGaloisNs298.IsMvpolyPolyExistsPred112) (ht : ArtinGaloisNs298.IsMvpolyPolyExistsPred220) (lm : IsPolynomialRingsEqPred1482) (schemes_curves_prop_of_mvpoly_poly_lem_68 : WittSubspaceNs918.IsAbsMemPred24 8) (polynomial_rings_eq_lem_5372 : WittSubspaceNs918.IsWittSubspaceIffPred12 8) (polyIdealPrimeDef : K.CardStruct106) (cl : PolynomialRingsNs1402.IsFinrankPrimeValExistsPred) (val_iff_lem_392 : PolynomialRingsNs1402.IsCompactMatrixNormExistsPred2)
    (polynomial_rings_eq_lem_4330 : PolynomialRingsNs1402.IsMatrixCardExistsPred4) (matrix_linear_le_lem_2338 : MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (card_le_lem_176 : MatrixLinearNs1876.IsCoreArithmeticLePred84) (core_arithmetic_eq_lem_3266 : MatrixLinearNs1876.IsArtinGaloisLtPred24) (artin_galois_eq_lem_5750 : MatrixLinearNs1876.IsFinrankExistsPred96) (matrix_linear_eq_lem_12876 : MatrixLinearNs1876.IsFinrankLePred64) : IsCoreArithmeticEqPred2798 :=
  core_arithmetic_prop_lem_802 MatrixLinearNs1442.abs_sum_le_lem_164 (MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_11552 a.G.f.val_fld_3636 a.G.f.val_fld_5364 core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_iff_lem_218 x.matrix_linear_prop_lem_1014 x.lv) (PolynomialRingsNs1360.val_mem_lem a.G.f.val_fld_2810 a.G.f.val_fld_4112 polyIdealPrimeDef) (AbelianHeightsNs296.convex_measure_le_lem_46 a.b.val_fld_5832 artinGaloisDef_1108 eq ht matrix_linear_eq_lem_12876)
    (MatrixLinearNs1612.matrix_linear_eq_lem_4950 x) (MatrixLinearNs1052.matrix_linear_eq_lem_5146 artinGaloisDef_1108 x.lv x.matrix_linear_eq_lem_3836 nu cl) (MatrixLinearNs394.core_arithmetic_exists_lem_32 a x d tr matrix_linear_le_lem_2338) (MatrixLinearNs1412.matrix_linear_dvd_lem_16 a x lp) lm schemes_curves_prop_of_mvpoly_poly_lem_68 polynomial_rings_eq_lem_5372 val_iff_lem_392 polynomial_rings_eq_lem_4330 card_le_lem_176 core_arithmetic_eq_lem_3266 artin_galois_eq_lem_5750 matrix_linear_eq_lem_12876
end MixedShimuraBounds.H
