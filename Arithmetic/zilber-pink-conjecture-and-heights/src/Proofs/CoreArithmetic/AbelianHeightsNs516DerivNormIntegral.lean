import Proofs.CoreArithmetic.TensorLiouvilleNs194CoreArithmeticEq
import Proofs.CoreArithmetic.QCoreArithmetic658
import Proofs.CoreArithmetic.MatrixLinearNs2644DerivNormIntegral
import Proofs.CombinatoricsGraph.ArtinGaloisNs2082MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs758MvpolyPolyCard
import Proofs.CoreArithmetic.PolynomialRingsNs758PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs188ArtinGaloisExists
import Proofs.ArtinGalois.ComplexAnalyticNs76ArtinGaloisLe

set_option autoImplicit false
namespace PureShimuraBounds.AbelianHeightsNs516
open CoreArithmeticNs2088 PureShimuraBounds.F.CoreArithmeticNs186 PureShimuraBounds.J TensorLiouvilleNs194
variable (o : SchemesCurvesNs36)
include o
theorem deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734 := B.MatrixLinearNs2644.deriv_norm_integral_le_lem (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_5948 o) (core_arithmetic_eq_lem_10630 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_22122 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o)
  (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o) (core_arithmetic_eq_lem_18500 o) (core_arithmetic_eq_lem_16114 o) (core_arithmetic_eq_lem_21466 o)
theorem norm_sum_eq_lem_28 : B.IsMatrixLinearLePred98 := B.ArtinGaloisNs2082.combinatorics_graph_eq_lem_5646 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o)
theorem mvpoly_poly_exists_lem_76 (F : ℕ → ℕ) (g : ArtinGaloisStruct594 F) (re : IsArtinGaloisExistsPred504 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)))) : Q.IsMvpolyPolyCardExistsPred32 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)))) :=
  have g1 := core_arithmetic_eq_lem_8354 g.toPolynomialRingsNs712
  have g2 := core_arithmetic_eq_lem_8354 g1
  Q.mvpoly_poly_exists_lem_76 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_18500 o) (deriv_norm_integral_le_lem o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_16022 o) _
    ⟨core_arithmetic_eq_lem_8354 g2, fun R => (g.linear_recurrence_eq_lem_96 R).trans ((combinatorics_graph_le_lem_2134 g.toPolynomialRingsNs712 R).trans ((combinatorics_graph_le_lem_2134 g1 R).trans (combinatorics_graph_le_lem_2134 g2 R)))⟩ re
    (Q.mvpoly_poly_le_of_submodule_lem (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_12626 o) _ g2 (MatrixLinearNs1292.PolynomialRingsNs1360.matrixLinearDef_1370 ⟨g1, fun _ => le_rfl⟩)
      (MatrixLinearNs1292.MatrixLinearNs462.det_card_le_of_matrix_lem_40 (MatrixLinearNs1292.matrix_linear_prop_of_mvpoly_poly_lem_16 g1.le) ⟨g1, fun _ => le_rfl⟩ (MatrixLinearNs1292.PolynomialRingsNs1360.matrixLinearDef_1370 ⟨g.toPolynomialRingsNs712, fun _ => le_rfl⟩)))
theorem core_arithmetic_prop_lem_3244 (polynomial_rings_prop_lem_952 : IsMatrixLinearExistsPred50) (F : ℕ → ℕ) (g : ArtinGaloisStruct594 F) (re : IsArtinGaloisExistsPred504 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)))) (h_step_hyp_18006 : IsArtinGaloisExistsPred504 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)))))
    (ok : ArtinGaloisStruct214 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F))))) : WittSubspaceNs138 := ComplexAnalyticNs76.top (coreArithmeticDef_62 o)
  (PureShimuraBounds.F.matrix_linear_exists_lem_1044 (abs_exists_lem o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o) (core_arithmetic_eq_lem_18500 o)
    (PureShimura.ArtinGaloisNs2422.M.combinatorics_graph_eq_lem_5002 (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_21624 o) (core_arithmetic_eq_lem_19596 o) (absDef_12 o) (matrix_linear_iff_of_mvpoly_poly_lem_2 o)))
  (PolynomialRingsNs1908.core_arithmetic_eq_lem_90 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_5308 o) (core_arithmetic_eq_lem_16022 o))
  (MatrixLinearRingNs4.ExpStruct28 (core_arithmetic_eq_lem_21152 o) (ComplexAnalyticNs70.polynomial_rings_eq_lem_338 (core_arithmetic_eq_lem_15506 o) (core_arithmetic_eq_lem_12650 o) (core_arithmetic_eq_lem_19040 o)) ComplexAnalyticNs70.complex_analytic_eq_lem_336 ConvexMeasureNs1412.cont_mem_lem_26 ConvexMeasureNs1412.convex_measure_eq_lem_4656 MatrixLinearNs248.polynomial_rings_mem_lem_436 MatrixLinearNs248.core_arithmetic_eq_lem_9302) PolynomialRingsNs758.polynomial_rings_eq_lem_5700
  (ArtinGaloisNs188.polynomial_rings_le_lem_176 (core_arithmetic_eq_lem_17924 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o) ArtinGaloisNs1606.artin_galois_eq_lem_4524 (TensorLiouvilleNs172.artin_galois_subset_lem_28 ArtinGaloisNs1606.artin_galois_eq_lem_4524)) polynomial_rings_prop_lem_952
  (PolynomialRingsNs758.polynomial_rings_eq_lem_5702 K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 K.CoreArithmeticNs186.polyIdealPrimeDef K.CoreArithmeticNs186.polynomialRingsDef_528 K.CoreArithmeticNs186.norm_le_lem_130) (PolynomialRingsNs758.val_mem_lem (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_18500 o) (deriv_norm_integral_le_lem o) (norm_sum_eq_lem_28 o) (core_arithmetic_eq_lem_14176 o)) _ ok h_step_hyp_18006 (mvpoly_poly_exists_lem_76 o F g re)
end PureShimuraBounds.AbelianHeightsNs516
