import Proofs.CoreArithmetic.JPolynomialRingsEqPart3
import Proofs.AbelianHeights.JMatrixLinearNs718
import Proofs.CoreArithmetic.CoreArithmeticNs3820CoreArithmetic2134
import Proofs.CoreArithmetic.MatrixLinearNs2856ArtinGalois58
import Proofs.CoreArithmetic.CoreArithmeticNs2006CoreArithmeticEq
import Proofs.MatrixLinear.ECoreArithmeticEq
import Proofs.MatrixLinear.EMatrixLinearEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs2340CoreArithmetic2274
import Proofs.CoreArithmetic.ArtinGaloisNs78ArtinGalois600
import Proofs.MatrixLinear.MatrixLinearNs1472Pull
import Proofs.PolynomialRings.ArtinGaloisNs78MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs78MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs1188MvpolyPolyMem
import Proofs.CoreArithmetic.BAbsSumLe
import Proofs.CoreArithmetic.CoreArithmeticNs2006CoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs1834Matrix52

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3820
open PureShimuraBounds (PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open PureShimuraBounds.K.CoreArithmeticNs186 ArtinGaloisNs298.J
theorem matrix_linear_exists_of_lin_indep_matrix_lem : MatrixLinearNs718 6 1 IsPolynomialRingsExistsPred346 := fun _ g _ => CoreArithmeticNs2006.matrix_linear_exists_of_lin_indep_matrix_lem g core_arithmetic_eq_lem_14936.pd (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_22408 ⟨⟩) CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 CoreArithmeticNs2352.combinatorics_graph_eq_lem_462
theorem IsCoreArithmeticEqPred10 : MatrixLinearNs718 6 2 IsCardSumExistsPred10 := matrix_linear_le_lem_32 (i := 1) (fun _ g (p : _ ∧ _) => E.matrix_linear_exists_lem_394 core_arithmetic_eq_lem_3384 g p.1 p.2) (matrix_linear_eq_lem_6810 (fun _ g _ => PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2006.sumDef_200 g) matrix_linear_exists_of_lin_indep_matrix_lem)
theorem core_arithmetic_eq_lem_23888 : IsPolynomialRingsEqPred1482 := MatrixLinearNs2856.core_arithmetic_eq_lem_23888 core_arithmetic_eq_lem_3384 (WittSubspaceNs918.CoreArithmeticNs3820.abs_exists_lem (by decide))
theorem matrixLinearDef_1116 : MatrixLinearNs642.MvpolyPolyCoeffStruct60 := MatrixLinearNs642.MatrixLinearNs1470.matrixLinearDef_1116 CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 CoreArithmeticNs2352.combinatorics_graph_eq_lem_462
theorem norm_integral_eq_of_measurable_lem : ArtinGaloisNs78.MatrixLinearNs2598 := ArtinGaloisNs78.norm_integral_eq_of_measurable_lem core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_10918 ⟨⟩)
theorem computable_eq_lem_10 : ArtinGaloisNs78.IsPolynomialRingsExistsPred64 := ArtinGaloisNs78.computable_eq_lem_10 core_arithmetic_eq_lem_3384 core_arithmetic_le_lem_4776 PureShimura.CoreArithmeticNs3740.T.card_eq_lem_402
theorem artin_galois_le_lem_1608 : ArtinGaloisNs78.DynamicalSetting := ArtinGaloisNs78.artin_galois_le_lem_1608 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_10918 ⟨⟩) (core_arithmetic_eq_lem_9232 ⟨⟩) (core_arithmetic_eq_lem_24802 ⟨⟩) norm_integral_eq_of_measurable_lem
theorem core_arithmetic_eq_lem_6454 (sep : ArtinGaloisNs78.IsPolyCoeffNatDegNeZeroPred8) : IsMatrixLinearEqZeroPred18 := by
  have li := PureShimuraBounds.B.ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16
  have IsNormLePred22 := PureShimuraBounds.B.convex_eq_lem_2 li
  have sp := PureShimuraBounds.B.ArtinGaloisNs1354.artin_galois_eq_lem_5126 li
  have matrix_linear_eq_lem_534 := PureShimura.CoreArithmeticNs3740.R.matrix_linear_eq_lem_9676 PureShimuraBounds.B.J.core_arithmetic_eq_lem_21578 PureShimura.CoreArithmeticNs3740.matrix_linear_eq_lem_3198
  have polynomial_rings_eq_lem_2330 := PureShimuraBounds.B.MatrixLinearNs1834.combinatorics_graph_prop_of_card_lem_12 (CoreArithmeticNs2720.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_3062 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_4294 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_22408 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_22260 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_7694 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_9818 ⟨⟩) CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 CoreArithmeticNs2352.combinatorics_graph_eq_lem_462 li
    (PureShimuraBounds.B.MatrixLinearNs1834.den (CoreArithmeticNs2720.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_22408 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_7694 ⟨⟩) (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_66 (CoreArithmeticNs2720.core_arithmetic_eq_lem_22260 ⟨⟩) MatrixLinearNs2372.core_arithmetic_eq_lem_24072)) MatrixLinearNs2372.core_arithmetic_eq_lem_24072
  have polynomial_rings_iff_lem_290 : MatrixLinearNs718 6 1 IsPolynomialRingsExistsPred364 := fun _ g _ => E.polynomial_rings_iff_lem_290 core_arithmetic_eq_lem_3384 g
  have card_nat_deg_norm_le_lem : MatrixLinearNs718 6 1 IsComplexAnalyticLePred8 := fun F g _ => MatrixLinearNs2340.core_arithmetic_prop_lem_2274 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 core_arithmetic_eq_lem_17920 core_arithmetic_le_lem_4776 core_arithmetic_eq_lem_20046.good norm_le_lem_130 IsNormLePred22 (PureShimuraBounds.B.MatrixLinearNs434.polyIdealPrimeDef MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 MatrixLinearNs2372.matrix_linear_eq_lem_5724)
    PureShimura.CoreArithmeticNs3740.T.card_eq_lem_402 polynomial_rings_eq_lem_2330 F g
  have g := PureShimuraBounds.J.core_arithmetic_le_lem_5724 (m := 6) le_rfl
  have g2 := PureShimuraBounds.J.abs_le_lem_2042 g 2
  obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_6810 IsCoreArithmeticEqPred10 (matrix_linear_eq_lem_6810 (up polynomial_rings_iff_lem_290 6 2) (up card_nat_deg_norm_le_lem 6 2)) _ g le_rfl
  exact core_arithmetic_prop_lem_176 IsAbsExistsPred10 _ g2 (fun R r => (PureShimuraBounds.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) a b c
    (ArtinGaloisNs78.artin_galois_prop_lem_600 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_10918 ⟨⟩) norm_integral_eq_of_measurable_lem core_arithmetic_le_lem_4776 li IsNormLePred22 sp matrix_linear_eq_lem_534 PureShimura.CoreArithmeticNs3740.T.card_eq_lem_402 _ g2)
    (ArtinGaloisNs78.MatrixLinearNs1472.matrix_linear_prop_lem_844 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_11936 ⟨⟩) (core_arithmetic_eq_lem_5860 ⟨⟩) core_arithmetic_eq_lem_23888 (OptimalSubvarieties.MatrixLinearNs192.AbelianHeightsNs112.artinGaloisDef_58 core_arithmetic_eq_lem_3384.G core_arithmetic_eq_lem_3384.l core_arithmetic_eq_lem_3384.k core_arithmetic_eq_lem_3384.b core_arithmetic_le_lem_4776 linear_recurrence_iff_lem_14.alg matrix_linear_eq_zero_lem_944.pair) (core_arithmetic_prop_lem_672 card_le_of_mvpoly_poly_lem_20) matrixLinearDef_1116
      computable_eq_lem_10 (ArtinGaloisNs78.coeffSumDef_2 core_arithmetic_eq_lem_4802.lv core_arithmetic_le_lem_4776 IsNormLePred22 sp matrix_linear_eq_lem_534 PureShimura.CoreArithmeticNs3740.T.card_eq_lem_402) (ArtinGaloisNs78.IsConvexMeasureIffPred li) artin_galois_le_lem_1608 sep
      (ArtinGaloisNs78.MatrixLinearNs1188.matrix_linear_eq_lem_4608 (CoreArithmeticNs1846.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_22408 ⟨⟩) core_arithmetic_eq_lem_3384.l.val_fld_5166 CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 norm_le_lem_130) _ g2)
end MixedShimuraBounds.J
