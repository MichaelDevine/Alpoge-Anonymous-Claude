import Proofs.CoreArithmetic.WittSubspaceNs918CoreArithmeticEq
import Proofs.PolynomialRings.MPolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs228PolynomialRings1496
import Proofs.MatrixLinear.MatrixLinearNs2614PolynomialRingsIff
import Proofs.PolynomialRings.MatrixLinearNs1010PolynomialRingsEq
import Proofs.ComplexAnalytic.AComplexAnalyticEq
import Proofs.PolynomialRings.JPolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs3696CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3696MatrixLinearEq
import Proofs.MatrixLinear.TMatrixLinearEqPart4
import Proofs.PolynomialRings.MixedShimuraMatrixLinear2552
import Proofs.PolynomialRings.MatrixLinearNs746CoreArithmeticEq
import Proofs.MatrixLinear.ConvexMeasureNs386MatrixLinear960
import Proofs.PolynomialRings.JMatrixLinearEq
import Proofs.AbelianHeights.MatrixLinearNs1428MatrixLinear8

set_option autoImplicit false
namespace WittSubspaceNs918
open PureShimura MixedShimura
structure artinGaloisDef_1172 : Prop where
  (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (matrixLinearDef_1116 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) (en : OptimalSubvarieties.MatrixLinearNs1428.IsPolynomialRingsEqPred1350) (matrix_linear_eq_lem_8048 : A.IsAnalyticDetDerivLePred) (surjDef_24 : ConvexMeasureNs386.MvpolyPolyStruct30)
  (complex_analytic_eq_lem_214 : IsWittSubspaceExistsPred196) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (core_arithmetic_le_lem_2090 : IsComplexAnalyticIffPred4) (core_arithmetic_eq_lem_11252 : IsCompactClosedAbsExistsPred) (coreArithmeticDef_1350 : IsComplexAnalyticExistsPred22) (fin : IsComplexAnalyticExistsPred72) (artin_galois_eq_lem_5126 : IsAbsMemPred50)
  (matrix_linear_eq_lem_9136 : IsComplexAnalyticLtPred4) (min : IsFinrankLePred80) (artin_galois_exists_lem_240 : IsLogNcardNormLePred) (two : MeasurableExpNormStruct) (card_le_of_mvpoly_poly_lem_20 : IsMvpolyPolyCardExistsPred24) (matrix_linear_exists_of_lin_indep_matrix_lem : IsSubmoduleAbsExistsPred50) (matrix_linear_eq_lem_1456 : IsCoreArithmeticExistsPred430) (matrix_linear_eq_lem_976 : IsCoreArithmeticExistsPred226) (dom : MatrixLinearNs1186) (aut : IsArtinGaloisExistsPred448)
  (matrix_linear_eq_lem_5780 : IsComplexAnalyticIffPred12) (den : MvpolyPolyStruct118) (polynomial_rings_eq_lem_3638 : ArtinGaloisStruct624) (matrix_linear_mem_lem_2748 : IsNormAbsSumExistsPred2) (polynomial_rings_le_lem_124 : IsValExistsPred26)
variable {k : ℕ} (b : artinGaloisDef_1172)
include b
theorem abs_exists_lem (lb : MatrixLinearNs380 k) (core_arithmetic_eq_lem_4136 : OptimalSubvarieties.MatrixLinearNs1428.IsMatrixExistsPred76 k) : SchemesCurvesNs450 k :=
  have mvpolyPolyDef_182 := polynomial_rings_eq_lem_1796 b.a
  have core_arithmetic_eq_lem_23704 := polynomial_rings_eq_lem_5372 lb b.a b.x
  have cl := polynomial_rings_prop_lem_1496 lb b.a b.x b.y.wp b.y.wz b.st b.core_arithmetic_eq_lem_9840 b.polynomial_rings_eq_of_matrix_lem_166 b.matrixLinearDef_1116
  have matrix_linear_mem_lem_2754 := polynomial_rings_eq_lem_1206 lb b.a
  have al := artin_galois_mem_lem_454 lb b.a b.x mvpolyPolyDef_182 b.poly_exists_lem_24 b.l1 b.sqrtNormIntegralDef core_arithmetic_eq_lem_23704 b.core_arithmetic_eq_lem_11252 (polynomial_rings_eq_lem_7078 lb b.a b.x b.convex_measure_eq_lem_2560 b.l1 b.sqrtNormIntegralDef core_arithmetic_eq_lem_23704 cl matrix_linear_mem_lem_2754)
  have as := complex_analytic_eq_lem_888 b.a b.x b.matrix_linear_eq_lem_8048 core_arithmetic_eq_lem_4136 b.en b.l1 b.core_arithmetic_le_lem_1308 b.core_arithmetic_le_lem_2090 b.complex_analytic_eq_lem_214
  have ju := polynomial_rings_eq_lem_4232 lb b.a b.x b.poly_exists_lem_24 b.l1 b.sqrtNormIntegralDef b.core_arithmetic_le_lem_1308 mvpolyPolyDef_182 as al
  have mk := matrix_linear_eq_lem_6474 lb b.a b.y
  have nb := matrix_linear_eq_lem_4774 b.a b.x lb b.y b.sqrtNormIntegralDef b.matrix_linear_eq_lem_1456 b.matrix_linear_eq_lem_976 b.matrix_linear_exists_of_lin_indep_matrix_lem b.poly_exists_lem_24 b.coreArithmeticDef_1350 b.l1 b.core_arithmetic_le_lem_1308 mvpolyPolyDef_182 core_arithmetic_eq_lem_23704 al b.two ju b.card_le_of_mvpoly_poly_lem_20
  ⟨lb, mvpolyPolyDef_182, core_arithmetic_eq_lem_23704, cl, matrix_linear_mem_lem_2754, al, polynomial_rings_mem_lem_68 lb b.a b.convex_measure_eq_lem_2560 core_arithmetic_eq_lem_23704 al, polynomial_rings_eq_lem_5488 b.a b.x b.poly_exists_lem_24 b.l1 mvpolyPolyDef_182 al, as, ju,
    matrix_linear_eq_lem_4748 lb b.a b.x b.convex_measure_eq_lem_2560 b.poly_exists_lem_24 b.l1 b.core_arithmetic_le_lem_2090 core_arithmetic_eq_lem_23704 mvpolyPolyDef_182 al, mk,
    fun S => core_arithmetic_eq_lem_15400 lb b.a b.x b.y.conj b.poly_exists_lem_24 b.coreArithmeticDef_1350 b.l1 b.sqrtNormIntegralDef b.core_arithmetic_le_lem_1308 b.fin mvpolyPolyDef_182 core_arithmetic_eq_lem_23704 al b.artin_galois_eq_lem_5126 b.matrix_linear_eq_lem_9136 S (mk S), core_arithmetic_eq_lem_3772 b.aut b.a b.x,
    matrix_linear_prop_lem_960 lb b.a b.x b.surjDef_24 b.convex_measure_eq_lem_2560 b.poly_exists_lem_24 b.core_arithmetic_eq_lem_11252 mvpolyPolyDef_182 core_arithmetic_eq_lem_23704 al b.dom b.aut b.matrix_linear_eq_lem_5780 b.den b.polynomial_rings_eq_lem_3638 b.matrix_linear_mem_lem_2748, nb.1, nb.2⟩
theorem polynomial_rings_eq_lem_7266 (f : SchemesCurvesNs450 k) (f' : SchemesCurvesNs450 (k + 1)) : MatrixLinearNs2076 (k + 1) :=
  have rel := matrix_linear_eq_lem_9158 f.lb b.a b.x b.y b.l1 f.core_arithmetic_eq_lem_23704 f.alg b.artin_galois_eq_lem_5126 b.two
  ⟨f', rel, matrix_linear_prop_lem_2552 f'.lb b.a b.x b.y b.convex_measure_eq_lem_2560 b.poly_exists_lem_24 b.l1 b.min b.artin_galois_exists_lem_240 f'.mod b.matrix_linear_eq_lem_9136 rel f'.matrix_linear_eq_lem_10468 f'.alg⟩
theorem linear_recurrence_eq_zero_of_submodule_matrix_lem_2 (hk : 8 ≤ k) (f : SchemesCurvesNs450 k) (mvpoly_poly_tot_deg_exists_lem_18 : ArtinGaloisNs298.IsWittSubspaceExistsPred94) (hb : ArtinGaloisNs298.IsMvpolyPolyFinrankLePred4) (lc : ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 k g (OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred108 g)) (S : WittSubspaceNs1120)
    (convexMeasureDef_866 : IsArtinGaloisExistsPred198 S) (sz : IsFinrankExistsPred202 S) (sum_exists_of_lin_indep_lem : IsFinrankExistsPred94 S) (artinGaloisDef_132 : IsArtinGaloisEqPred1432 S) : IsArtinGaloisExistsPred366 k S ∧ CoreArithmeticNs1604 k S := by
  have polynomial_rings_eq_lem_3548 := artin_galois_prop_lem_322 f.lb b.a b.x (abelian_heights_eq_lem_264 mvpoly_poly_tot_deg_exists_lem_18 hk) (abelian_heights_le_lem_1016 b.a.l lc) (abelian_heights_eq_lem_1782 hb (by omega)) b.polynomial_rings_le_lem_124 f.mod f.val_fld_6344 f.core_arithmetic_eq_lem_18220 S (f.matrix_linear_eq_lem_6474 S) (f.spec S) convexMeasureDef_866 sz sum_exists_of_lin_indep_lem artinGaloisDef_132
  refine ⟨polynomial_rings_eq_lem_3548, fun g M l a => ?_⟩
  have h3 := primeCardDef l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.abelian_heights_le_lem_94 g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, polynomial_rings_eq_lem_3548 g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end WittSubspaceNs918
