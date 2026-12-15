import Proofs.MatrixLinear.QSubmoduleLe64
import Proofs.ArtinGalois.FArtinGaloisMvpolyPart2
import Proofs.PolynomialRings.MatrixLinearNs352PolynomialRingsEq
import Proofs.MatrixLinear.PolynomialRingsNs1360AbsExists220
import Proofs.MatrixLinear.MatrixLinearNs462MvpolyPolyCard

set_option autoImplicit false
namespace PureShimuraBounds.Q
open PureShimura PureShimuraBounds.J PureShimuraBounds.K

theorem core_arithmetic_prop_lem_658 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14)
    (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (matrixDef_896 : MvpolyPolyCoeffStruct26) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (matrix_linear_le_lem_2338 : PureShimuraBounds.F.IsArtinGaloisLtPred6) (fa : PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28) (F : ℕ → ℕ) (g : ArtinGaloisStruct594 F)
    (re : IsArtinGaloisExistsPred504 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)))) (ok : ArtinGaloisStruct214 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F))))) : CoreArithmeticNs120 :=
  have g1 := core_arithmetic_eq_lem_8354 g.toPolynomialRingsNs712
  have g2 := core_arithmetic_eq_lem_8354 g1
  have coreArithmeticDef_2204 : ArtinGaloisStruct594 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F))) := ⟨core_arithmetic_eq_lem_8354 g2, fun R => (g.linear_recurrence_eq_lem_96 R).trans ((combinatorics_graph_le_lem_2134 g.toPolynomialRingsNs712 R).trans ((combinatorics_graph_le_lem_2134 g1 R).trans (combinatorics_graph_le_lem_2134 g2 R)))⟩
  PureShimuraBounds.F.MatrixLinearNs352.polynomial_rings_eq_lem_382 matrix_linear_le_lem_2338 fa (val_mem_lem lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1) _ ok (PureShimuraBounds.F.artin_galois_prop_lem_1096 lv fr ho ch nu mvpolyPolyIdealDef_138 CoreArithmeticNs186.norm_le_lem_130 CoreArithmeticNs186.polynomialRingsDef_528 (CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ) CoreArithmeticNs186.polyIdealPrimeDef _ coreArithmeticDef_2204)
    (mvpoly_poly_exists_lem_76 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem matrixDef_896 mvpolyPolyIdealDef_138 _ coreArithmeticDef_2204 re (mvpoly_poly_le_of_submodule_lem core_arithmetic_le_lem_6338 sp _ g2 (MatrixLinearNs1292.PolynomialRingsNs1360.matrixLinearDef_1370 ⟨g1, fun _ => le_rfl⟩)
      (MatrixLinearNs1292.MatrixLinearNs462.det_card_le_of_matrix_lem_40 (MatrixLinearNs1292.matrix_linear_prop_of_mvpoly_poly_lem_16 g1.le) ⟨g1, fun _ => le_rfl⟩ (MatrixLinearNs1292.PolynomialRingsNs1360.matrixLinearDef_1370 ⟨g.toPolynomialRingsNs712, fun _ => le_rfl⟩))))

end PureShimuraBounds.Q
