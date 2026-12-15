import Proofs.CoreArithmetic.CoreArithmeticNs16DetMatrixCard
import Proofs.PolynomialRings.PolynomialRingsNs388MvpolyPolyCoeff
import Proofs.CoreArithmetic.MatrixLinearNs394CoreArithmeticLe
import Proofs.ArtinGalois.MatrixLinearNs416AbsIff174
import Proofs.MatrixLinear.MatrixLinearNs2700MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2700ArtinGaloisEq
import Proofs.MatrixLinear.WittSubspaceNs178ComplexAnalytic56
import Proofs.CoreArithmetic.WittSubspaceNs178MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1426MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs688PolynomialRingsLe
import Proofs.MatrixLinear.ArtinGaloisNs2428AbsExists
import Proofs.CoreArithmetic.ArtinGaloisNs188CoreArithmetic452
import Proofs.ComplexAnalytic.ComplexAnalyticNs152Inj
import Proofs.ComplexAnalytic.ComplexAnalyticNs152SuppCoeffLe
import Proofs.ArtinGalois.ComplexAnalyticNs152MatrixLinearNe
import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302
import Proofs.CoreArithmetic.PolynomialRingsNs882CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs434CoreArithmeticEq

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs186
open PureShimura
structure MatrixLinearNs1762 : Prop where
  (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.MatrixLinearNs1270) (tendsto_norm_eventually_lem : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsTendstoNormEventuallyPred) (bp : CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30) (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (complexAnalyticDef_134 : CombinatoricsGraphNs1064.IsArtinGaloisEqPred1510) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302)
  (ch : PureShimura.N.PolynomialRingsMapsNs) (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (matrixLinearDef_1552 : Z.CoreArithmeticNs2176) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (complex_analytic_eq_lem_432 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448)
  (lv : PureShimura.F.CanonicalHeights) (c2 : PureShimura.F.ArtinGaloisNs674) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_3346 : PureShimura.F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (IsProdLePred14 : PureShimura.F.IsAbsLtPred10)
  (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : PureShimura.IsArtinGaloisExistsPred504) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70)
  (tensorKronecker : CoreArithmeticNs3740.ArtinGaloisStruct496) (tr : CoreArithmeticNs3740.ArtinGaloisNs3102) (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (sum_le_lem_556 : MatrixLinearNs1676.IsDiffContNormExistsPred) (f1 : MatrixLinearNs1676.IsMatrixNormExistsPred) (fg : MatrixLinearNs1676.IsNormExistsPred60) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (deriv_norm_integral_le_lem_2 : PolynomialRingsNs1568.MvpolyPolyIdealStruct6)
  (ja : PolynomialRingsNs1568.MvpolyPolyMatrixStruct36)
  (artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : MatrixLinearNs826.IsBijIffPred) (val_le_lem_110 : MatrixLinearNs826.IsLogHeightSeparableExistsPred) (id : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (IsMatrixSumEqPred2 : MatrixLinearNs826.IsCoreArithmeticLtPred76) (pf : MatrixLinearNs826.MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : MatrixLinearNs826.IsCardExistsPred114) (sp : MatrixLinearNs826.IsMatrixLinearEventuallyPred32) (mvpoly_poly_le_of_submodule_lem : MatrixLinearNs826.IsPolynomialRingsExistsPred372)
  (matrixLinearDef_486 : MatrixLinearNs826.IsMatrixLinearExistsPred546) (polynomial_rings_eq_lem_4406 : MatrixLinearNs826.IsCompactNormIffPred) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (un : MatrixLinearNs826.MatrixStruct100) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (el : MatrixLinearNs826.IsAbsExistsPred82) (fx : MatrixLinearNs826.ArtinGaloisStruct484) (absDef_436 : MatrixLinearNs826.IsFinrankInjEqZeroPred)
  (convexMeasureDef_662 : MatrixLinearNs826.IsSchemesCurvesExistsPred116) (hk : MatrixLinearNs826.IsPolynomialRingsIffPred40) (h2 : MatrixLinearNs826.IsPolynomialRingsEqPred1016) (matrix_deriv_coeff_eq_lem : MatrixLinearNs826.IsComplexAnalyticEqPred288)
variable (H : MatrixLinearNs1762) {F : ℕ → ℕ}
include H
theorem polynomial_rings_prop_lem_16 : CoreArithmeticNs16.PolynomialRingsNs2228 := ⟨H.cn, H.ch, H.artinGaloisDef_260, H.artinGaloisDef_132, H.det_deriv_eq_lem_6, H.val_le_lem_110, H.id, H.polynomialRingsDef_692, H.primeDef_258, H.IsMatrixSumEqPred2, H.pf, H.polynomial_rings_prop_lem_664, H.sp, H.mvpoly_poly_le_of_submodule_lem, H.matrixLinearDef_486, H.polynomial_rings_eq_lem_4406, H.IsMvpolyPolyCardExistsPred10, H.gp,
  ComplexAnalyticNs152.IsSuppAbsLePred H.mvpolyPolyDef_182 H.matrixLinearDef_1552, PolynomialRingsNs882.matrix_linear_prop_of_mvpoly_poly_lem_16⟩
theorem norm_le_lem_672 : IsNormExistsPred70 := MatrixLinearNs434.core_arithmetic_eq_lem_19706 H.poly_prop_of_coeff_lem_4 H.f1
theorem artin_galois_eq_lem_1990 : CoreArithmeticNs1860 (A 20) := ComplexAnalyticNs152.artin_galois_eq_lem_1990 H.complex_analytic_eq_lem_432 H.gp
theorem val_iff_lem_392 : IsCompactMatrixNormExistsPred2 := ArtinGaloisNs188.val_iff_lem_392 H.poly_prop_of_coeff_lem_4 H.deriv_norm_integral_le_lem_2 H.matrix_linear_le_of_matrix_lem_2 H.f1
theorem complex_analytic_prop_lem_56 : IsArtinGaloisExistsPred474 := ComplexAnalyticNs152.complex_analytic_prop_lem_56 H.ch H.matrix_linear_le_lem_368 H.mvpolyPolyDef_182 H.polynomialRingsDef_692 H.tendsto_norm_eventually_lem H.coreArithmeticDef_1672 H.complexAnalyticDef_134 H.IsNormLePred22 H.matrix_linear_le_of_matrix_lem_2 H.pr (val_iff_lem_392 H)
theorem core_arithmetic_prop_lem_3786 (b : ∀ G, PolynomialRingsNs712 G → IsPolynomialRingsEqPred1620 G) (g : PolynomialRingsNs712 F) (en : IsPolynomialRingsExistsPred186 F) (sr : IsPolynomialRingsEqPred606 F) (artinGaloisDef_94 : IsArtinGaloisEqPred2226 F) (sp : CoreArithmeticNs1074 F) (de : CoreArithmeticNs3728 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F) :
    CardNcardAbsStruct2 (IsCombinatoricsGraphLePred60^[9] F) := MatrixLinearNs394.complex_analytic_prop_lem_44 F g en sr artinGaloisDef_94 sp de matrix_linear_exists_lem_470 fun G g =>
  ⟨fun _ => ArtinGaloisNs188.core_arithmetic_prop_lem_452 H.lv H.poly_prop_of_coeff_lem_4 H.it H.ho H.hc H.tensorKronecker H.tr H.gp H.matrix_linear_le_of_matrix_lem_2 H.deriv_norm_integral_le_lem_2 H.f1 MatrixLinearNs2700.artin_galois_eq_lem_4524 (artin_galois_eq_lem_1990 H) g,
    WittSubspaceNs178.core_arithmetic_eq_lem_2456 H.cn H.tensorKronecker H.sum_eq_lem_2258 H.matrix_linear_exists_lem_470 H.IsProdLePred14 H.polynomialRingsDef_692 H.bp H.sl H.coreArithmeticDef_1672 H.fg H.complex_analytic_eq_lem_634 g, WittSubspaceNs178.card_prod_le_lem_40 H.cn H.tensorKronecker g H.mvpolyPolyIdealDef_138 H.fg,
    MatrixLinearNs2700.pull H.poly_prop_of_coeff_lem_4 H.matrix_linear_le_of_matrix_lem_2 H.cn H.polynomialRingsDef_692 H.sum_le_lem_556 H.f1 (norm_le_lem_672 H) (MatrixLinearNs2700.matrix_linear_eq_lem_9136 H.lv H.core_arithmetic_le_lem_6338 H.complex_analytic_eq_lem_634 H.abs_subset_lem) g, b G g⟩
theorem top (g : PolynomialRingsNs712 F) (al : CardNcardAbsStruct2 F) (de : CoreArithmeticNs3728 F) (mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs452 F) : IsMatrixLinearExistsPred516 (IsCombinatoricsGraphLePred60^[9] F) := MatrixLinearNs394.polynomial_rings_mem_lem_534 F g H.matrix_deriv_coeff_eq_lem H.h2 al de mvpoly_poly_le_of_submodule_lem fun G g =>
  have co := PolynomialRingsNs688.cone_2 (val_iff_lem_392 H) (ArtinGaloisNs188.polynomial_rings_eq_lem_4330 H.matrix_linear_le_of_matrix_lem_2 MatrixLinearNs2700.artin_galois_eq_lem_4524) G g
  ⟨MatrixLinearNs1426.matrix_linear_eq_lem_4374 H.cn H.tensorKronecker H.sum_eq_lem_2258 g, co, PolynomialRingsNs688.polynomial_rings_eq_lem_6178 H.lv H.ho H.nu ArtinGaloisNs188.IsSubmoduleIffPred G g, PolynomialRingsNs388.polynomial_rings_prop_lem_1746 H.det_deriv_eq_lem_6 H.lv H.core_arithmetic_le_lem_6338 H.complex_analytic_eq_lem_634 H.abs_subset_lem H.cn H.polynomialRingsDef_692 H.hc H.ce H.primeDef_258
    H.tensor_liouville_eq_lem H.el H.id H.polynomial_rings_prop_lem_664 H.pf (CoreArithmeticNs16.core_arithmetic_eq_lem_18438 (polynomial_rings_prop_lem_16 H)) (norm_le_lem_672 H) (artin_galois_eq_lem_1990 H) g (PolynomialRingsNs882.artin_galois_prop_lem_2328 H.lv H.poly_prop_of_coeff_lem_4 H.it H.ho (abs_le_lem_2042 g three_pos))
      (PolynomialRingsNs882.core_arithmetic_eq_lem_24658 H.lv H.poly_prop_of_coeff_lem_4 H.it H.ho H.core_arithmetic_le_lem_6338 H.complex_analytic_eq_lem_634 H.abs_subset_lem H.cn H.polynomialRingsDef_692 g) co, MatrixLinearNs416.matrix_linear_eq_of_ideal_lem H.cn H.artinGaloisDef_132 H.det_deriv_eq_lem_6 H.id H.polynomialRingsDef_692 H.c2 H.un H.primeDef_258 H.core_arithmetic_le_lem_6338 H.val_fld_3346 H.abs_subset_lem
        H.IsMvpolyPolyCardExistsPred10 H.tensor_liouville_eq_lem H.matrix_linear_eq_lem_10350 H.el H.fx H.absDef_436 H.mvpoly_poly_le_of_submodule_lem H.matrixLinearDef_486 H.convexMeasureDef_662 H.hk g⟩
theorem PolynomialRingsStruct250 (b : ∀ G, PolynomialRingsNs712 G → IsPolynomialRingsEqPred1620 G) (g : PolynomialRingsNs712 F) (en : IsPolynomialRingsExistsPred186 F) (sr : IsPolynomialRingsEqPred606 F) (artinGaloisDef_94 : IsArtinGaloisEqPred2226 F) (sp : CoreArithmeticNs1074 F) (de : CoreArithmeticNs3728 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F) :
    IsMatrixLinearExistsPred516 (IsCombinatoricsGraphLePred60^[9] (IsCombinatoricsGraphLePred60^[9] F)) := by
  have a := core_arithmetic_prop_lem_3786 H b g en sr artinGaloisDef_94 sp de matrix_linear_exists_lem_470
  rw [abs_le_lem_1068 F] at a ⊢
  exact top H (abs_le_lem_2042 g (by norm_num)) a (de.mono (polynomial_rings_le_lem_860 g (j := 1) (by norm_num))) ((ArtinGaloisNs2428.artin_galois_eq_lem_6632 g matrix_linear_exists_lem_470).mono (polynomial_rings_le_lem_860 g (j := 99) (by norm_num)))
end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs186
