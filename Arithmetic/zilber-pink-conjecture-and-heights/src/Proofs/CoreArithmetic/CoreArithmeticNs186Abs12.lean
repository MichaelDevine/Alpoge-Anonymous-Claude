import Proofs.CoreArithmetic.CoreArithmeticNs2088SchemesCurvesNs36
import Proofs.ArtinGalois.FArtinGaloisLePart2
import Proofs.ArtinGalois.MArtinGaloisEqPart2
import Proofs.CombinatoricsGraph.MAbelianHeightsLe
import Proofs.MatrixLinear.ArtinGaloisNs2926PolynomialRingsEq
import Proofs.ArtinGalois.PolynomialRingsNs632ConvexMeasureEq
import Proofs.ArtinGalois.FArtinGaloisExists

set_option autoImplicit false
namespace PureShimuraBounds.F.CoreArithmeticNs186
open CoreArithmeticNs2088
variable (o : SchemesCurvesNs36)
include o
theorem absDef_12 : IsAbsIffPred22 := PureShimura.WittSubspaceNs26.M.artin_galois_eq_lem_2284 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19596 o)
theorem matrix_linear_iff_of_mvpoly_poly_lem_2 : IsArtinGaloisMemPred16 := PureShimura.ArtinGaloisNs2422.M.artin_galois_prop_lem_656 (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_21624 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_10416 o) (core_arithmetic_eq_lem_18268 o)
  (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_14176 o) (absDef_12 o) (core_arithmetic_eq_lem_1030 o)
theorem linear_recurrence_eq_of_computable_lem : IsArtinGaloisExistsPred570 := PolynomialRingsNs632.artin_galois_eq_lem_5626 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_16222 o) (core_arithmetic_eq_lem_11280 o)
theorem coreArithmeticDef_62 : IsArtinGaloisLtPred6 := PureShimura.MatrixLinearNs806.ArtinGaloisNs1886.artin_galois_prop_lem_788 (core_arithmetic_eq_lem_4154 o) (core_arithmetic_eq_lem_10422 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_21624 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_5670 o)
  (core_arithmetic_eq_lem_15866 o) (absDef_12 o) (core_arithmetic_eq_lem_12524 o) (linear_recurrence_eq_of_computable_lem o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_3780 o)
theorem abs_exists_lem : CoreArithmeticNs1418.ArtinGaloisNs2422.K.SchemesCurvesNs450 := ⟨core_arithmetic_eq_lem_3994 o, core_arithmetic_eq_lem_4154 o, core_arithmetic_eq_lem_18268 o, core_arithmetic_eq_lem_23308 o, core_arithmetic_eq_lem_10422 o, core_arithmetic_eq_lem_23154 o, core_arithmetic_eq_lem_14176 o, core_arithmetic_eq_lem_22122 o, core_arithmetic_eq_lem_24954 o, core_arithmetic_eq_lem_14420 o, core_arithmetic_eq_lem_16584 o⟩
theorem matrix_linear_exists_lem : IsMvpolyPolyTotDegExistsPred28 := matrixDef_10 (abs_exists_lem o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o)
  (core_arithmetic_eq_lem_18500 o) (PureShimura.ArtinGaloisNs2422.M.combinatorics_graph_eq_lem_5002 (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_21624 o) (core_arithmetic_eq_lem_19596 o) (absDef_12 o) (matrix_linear_iff_of_mvpoly_poly_lem_2 o))
theorem combinatoricsGraphDef_36 : IsArtinGaloisExistsPred144 := ArtinGaloisNs2926.matrix_linear_eq_lem_4436 (core_arithmetic_eq_lem_15170 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o) (core_arithmetic_eq_lem_11378 o) (core_arithmetic_eq_lem_8756 o) (core_arithmetic_eq_lem_20030 o)
  (core_arithmetic_eq_lem_20756 o)
theorem artinGaloisDef_132 (S : PureShimura.WittSubspaceNs1120) : PureShimura.IsArtinGaloisEqPred1432 S := core_arithmetic_eq_lem_22618 o S (core_arithmetic_eq_lem_17468 o S) (core_arithmetic_eq_lem_14684 o S) (core_arithmetic_eq_lem_8504 o S)
theorem subsetEqualIndicator (finrankDef_12 : IsArtinGaloisExistsPred554) : Uniform2 := Nonempty.elim (core_arithmetic_eq_lem_7308 o) fun S =>
  core_arithmetic_prop_lem_1362 (matrix_linear_exists_lem o) (linear_recurrence_eq_of_computable_lem o) (core_arithmetic_eq_lem_1330 o) (coreArithmeticDef_62 o) (PolynomialRingsNs632.artin_galois_eq_lem_3436 (core_arithmetic_eq_lem_24960 o) (absDef_12 o)) (combinatoricsGraphDef_36 o) finrankDef_12 (artinGaloisDef_132 o S)
theorem finrankDef_12 : IsArtinGaloisExistsPred554 := artin_galois_exists_lem_806 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_5308 o) (core_arithmetic_eq_lem_16022 o)
omit o in
theorem ncard_eq_lem (h : ZetaLSeriesNs26.CoreArithmeticNs2660) : Uniform2 := subsetEqualIndicator ⟨h.schemesCurvesDef_654, h.ch⟩ (finrankDef_12 ⟨h.schemesCurvesDef_654, h.ch⟩)
end PureShimuraBounds.F.CoreArithmeticNs186
