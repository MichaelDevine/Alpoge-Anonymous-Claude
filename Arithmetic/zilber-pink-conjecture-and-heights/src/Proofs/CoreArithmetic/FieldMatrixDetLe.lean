module
public import Proofs.CoreArithmetic.FieldConvexMeasureEq
public import Proofs.CoreArithmetic.FieldSumLe868
public import Proofs.MatrixLinear.FieldMatrixLinearLe
public import Proofs.CoreArithmetic.FieldSumLe1394

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem matrix_det_le_lem_22 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) : (Z.IsConvexMeasureEqZeroPred14 c k a₀).matrix_linear_le_lem_12 ≤ c.matrix_linear_le_lem_12 / ((k : ℝ) * a₀) := by
  rw [Z.core_arithmetic_eq_lem_2960]
  exact div_le_div_of_nonneg_right (Z.core_arithmetic_le_lem_2352 c) (by positivity)

theorem core_arithmetic_le_of_matrix_det_lem_8 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {y : M.F} {n : ℕ} (hy : ConvexMeasureNs836 y n) {w : R.F}
    (hw : dist w (Z.primeDef_126 y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.CoreArithmeticNs28 c x q ≤ Or) :
    (c.matrixDef_630 (toF g) y n - Or - 6 * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 c)) / ((k : ℝ) * a₀) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 x w (Z.IsConvexMeasureEqZeroPred14 c k a₀) := by
  have h1 := Z.matrix_linear_le_of_matrix_det_lem_52 c hg hgx hy hq
  have h2 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := Z.coreArithmeticDef_1930 c) (s := x) (z := Z.primeDef_126 y) (z' := w)
  have h3 : dist (Z.primeDef_126 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (Z.coreArithmeticDef_1930 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.core_arithmetic_eq_lem_19412]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem core_arithmetic_le_of_matrix_det_lem (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (PrimeZmodPrimeStruct P)} (hgx : g.map ι = matrixDef_26 x) {y : M.F} {n : ℕ} (hy : ConvexMeasureNs836 y n) {w : R.F}
    (hw : dist w (Z.primeDef_126 y) ≤ 3) :
    (c.matrixDef_630 (toF g) y n - c.matrix_linear_le_lem_12 - 6 * norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 c)) / ((k : ℝ) * a₀) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 x w (Z.IsConvexMeasureEqZeroPred14 c k a₀) - (Z.IsConvexMeasureEqZeroPred14 c k a₀).matrix_linear_le_lem_12 := by
  have hb := Z.sum_le_lem_868 c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.matrix_linear_le_of_matrix_det_lem_52 c hg hgx hy (le_refl (2 * n))
  have h2 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := Z.coreArithmeticDef_1930 c) (s := x) (z := Z.primeDef_126 y) (z' := w)
  have h3 : dist (Z.primeDef_126 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (Z.coreArithmeticDef_1930 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.core_arithmetic_eq_lem_19412, Z.core_arithmetic_eq_lem_2960, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem sum_le_lem_1418 {m : ℕ} (D : ConvexMeasureNs2026.Data2 M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, tensorLiouvilleDef_126 (D.z v) y) / ((k : ℝ) * a₀) ≤ tensorLiouvilleDef_126 (Z.IsConvexMeasureEqZeroPred14 D.matrixLinearDef_38 k a₀) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 P) (Z.primeDef_126 y)) := by
  have h := Z.sum_le_lem_56 D y
  rw [IsConvexMeasureEqZeroPred14, CoreArithmeticNs3666.convex_measure_eq_lem_1146, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
