module
public import Proofs.TensorLiouville.PlaquetteModelsPolynomialRingsPoints
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLtPart3
import Proofs.CoreArithmetic.ChoiceCoreArithmeticLePart4
import Proofs.CoreArithmetic.ChoiceCoreArithmeticLePart3
import Proofs.CoreArithmetic.ChoiceCardEq288Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels

private theorem Choice.matrix_linear_eq_of_matrix_lem_4 {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g) : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P := by
  exact ⟨
    h.matrix_linear_le_lem_2040, h.polynomial_rings_le_lem_1078, h.core_arithmetic_le_lem_1400, h.core_arithmetic_le_lem_2942, h.core_arithmetic_le_lem_1704, h.core_arithmetic_le_lem_6436, h.core_arithmetic_le_lem_3714, h.core_arithmetic_le_lem_4550,
    h.core_arithmetic_le_lem_5488, h.core_arithmetic_le_lem_2474, h.core_arithmetic_le_lem_6670, h.core_arithmetic_le_lem_5788, h.core_arithmetic_le_lem_6556, h.core_arithmetic_le_lem_3056, h.core_arithmetic_le_lem_962, h.core_arithmetic_le_lem_6764,
    h.core_arithmetic_le_lem_6744, h.core_arithmetic_le_lem_5412, h.core_arithmetic_le_lem_922, h.core_arithmetic_eq_lem_21712, h.core_arithmetic_le_lem_5192, h.core_arithmetic_le_lem_1694, h.CoreArithmeticNs646, h.MatrixLinearNs96,
    h.core_arithmetic_le_lem_108, h.submoduleMatrixDef, h.sum_le_lem_8, h.sqrtNormIntegralDef, h.core_arithmetic_le_lem_1308, h.core_arithmetic_le_lem_2090, h.core_arithmetic_le_lem_6338, h.core_arithmetic_le_lem_4034,
    h.core_arithmetic_le_lem_1406, h.MatrixLinearNs2180, h.mvpoly_poly_eq_lem_1986, h.polynomial_rings_eq_lem_4406, h.polynomial_rings_eq_lem_3516, h.polynomial_rings_exists_lem_690, h.core_arithmetic_le_lem_4402, h.core_arithmetic_le_lem_4728,
    h.core_arithmetic_le_lem_2850, h.core_arithmetic_le_lem_3670, h.core_arithmetic_le_lem_3792, h.core_arithmetic_le_lem_5312, h.core_arithmetic_le_lem_5848, h.core_arithmetic_le_lem_5370, h.core_arithmetic_le_lem_5186, h.core_arithmetic_le_lem_2266,
    h.core_arithmetic_le_lem_6098, h.core_arithmetic_le_lem_1468, h.core_arithmetic_le_lem_5274, h.core_arithmetic_le_lem_3478, h.core_arithmetic_le_lem_2594, h.core_arithmetic_le_lem_488, h.core_arithmetic_le_lem_6274, h.core_arithmetic_eq_lem_4596,
    h.core_arithmetic_le_lem_336, h.core_arithmetic_le_lem_4968, h.abs_le_lem_1948, h.core_arithmetic_le_lem_6042, h.core_arithmetic_le_lem_2172, h.core_arithmetic_le_lem_2844, h.core_arithmetic_le_lem_4686, h.core_arithmetic_le_lem_644,
    h.core_arithmetic_le_lem_6394, h.core_arithmetic_le_lem_4148, h.convexMeasureDef_34, h.deriv_eq_lem_18, h.combinatorics_graph_eq_lem_46, h.core_arithmetic_le_lem_3474, h.combinatorics_graph_eq_lem_3330, h.core_arithmetic_le_lem_94,
    h.core_arithmetic_le_lem_5742, h.core_arithmetic_le_lem_5916, h.core_arithmetic_le_lem_306, h.core_arithmetic_le_lem_2382, h.core_arithmetic_le_lem_2118, h.core_arithmetic_le_lem_1870, h.core_arithmetic_le_lem_5120, h.core_arithmetic_le_lem_310,
    h.core_arithmetic_le_lem_4272, h.core_arithmetic_le_lem_728, h.core_arithmetic_le_lem_3762, h.core_arithmetic_le_lem_4026, h.core_arithmetic_le_lem_2336, h.core_arithmetic_le_lem_2308, h.core_arithmetic_le_lem_4278, h.core_arithmetic_le_lem_4502,
    h.core_arithmetic_le_lem_3508, h.core_arithmetic_le_lem_5934, h.core_arithmetic_le_lem_1500, h.core_arithmetic_le_lem_2868, h.core_arithmetic_le_lem_4816, h.core_arithmetic_le_lem_3286, h.core_arithmetic_le_lem_2686, h.core_arithmetic_le_lem_648,
    h.core_arithmetic_le_lem_2076, h.core_arithmetic_le_lem_638, h.core_arithmetic_le_lem_6374, h.core_arithmetic_prop_of_abs_lem_20⟩

set_option linter.unusedVariables false in
theorem core_arithmetic_exists_lem_416 (k : PolynomialRingsPointsNs) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10, linear_recurrence_eq_lem_844.e' = e' →
    0 < linear_recurrence_eq_lem_844.K → ∃ P, ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P := by
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, hc⟩ := core_arithmetic_exists_lem_312 k h1 h3
  refine ⟨e', matrix_linear_eq_zero_lem_1192, fun linear_recurrence_eq_lem_844 h_le_hyp_14932 _ => ?_⟩
  obtain ⟨P, g, hP⟩ := hc linear_recurrence_eq_lem_844 h_le_hyp_14932
  exact ⟨P, hP.matrix_linear_eq_of_matrix_lem_4⟩

end PlacedTensorLiouville.PlaquetteModels
