module
public import Proofs.CoreArithmetic.FieldPrimePrime4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

def IsConvexMeasureEqZeroPred14 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) : ConvexMeasureNs1422 (primePrimeDef_4 P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.coreArithmeticDef_1930 c

theorem core_arithmetic_eq_lem_20716 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (PrimeZmodPrimeStruct P)) :
    (Z.IsConvexMeasureEqZeroPred14 c k a₀).convex_measure_eq_lem_120 s = ((k : ℝ≥0) * a₀)⁻¹ • Z.coreArithmeticDef_1612 c (IsConvexMeasureExistsPred2 s) := by
  simp only [IsConvexMeasureEqZeroPred14, ConvexMeasureNs1422.convex_measure_le_lem_1786, Z.core_arithmetic_lt_lem_360]

theorem core_arithmetic_eq_lem_19412 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (PrimeZmodPrimeStruct P)) (z : R.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (Z.IsConvexMeasureEqZeroPred14 c k a₀) = ConvexMeasureNs1422.convex_measure_le_lem_46 s z (Z.coreArithmeticDef_1930 c) / ((k : ℝ) * a₀) := by
  rw [IsConvexMeasureEqZeroPred14, ConvexMeasureNs1422.convex_measure_lt_lem_58, div_eq_inv_mul]
  push_cast
  ring

theorem core_arithmetic_eq_lem_3038 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (Z.IsConvexMeasureEqZeroPred14 c k a₀) = norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 c) / ((k : ℝ) * a₀) := by
  rw [IsConvexMeasureEqZeroPred14, convex_measure_eq_lem_6884, div_eq_inv_mul]
  push_cast
  ring

theorem core_arithmetic_eq_lem_9992 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) : (Z.IsConvexMeasureEqZeroPred14 c k a₀).ConvexMeasureNs310 := by
  unfold ConvexMeasureNs1422.ConvexMeasureNs310
  rw [IsConvexMeasureEqZeroPred14, ConvexMeasureNs1422.sum_eq_lem_966]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.core_arithmetic_le_lem_2444 c).1

theorem core_arithmetic_eq_lem_2960 (c : CoreArithmeticNs2430 M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.IsConvexMeasureEqZeroPred14 c k a₀).matrix_linear_le_lem_12 = (Z.coreArithmeticDef_1930 c).matrix_linear_le_lem_12 / ((k : ℝ) * a₀) := by
  unfold ConvexMeasureNs1422.matrix_linear_le_lem_12
  rw [IsConvexMeasureEqZeroPred14, ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
