module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart9
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

def primePrimeDef_4 (P : Nat.Primes) : ConvexMeasureNs412 (PrimeZmodPrimeStruct P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  ConvexMeasureNs412.convexMeasureDef_12 (PrimeZmodPrimeStruct P) P.1

theorem ideal_prime_eq_lem_2 (P : Nat.Primes) : (primePrimeDef_4 P).Q 0 = 1 := by
  simp [ConvexMeasureNs412.Q]

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

def coreArithmeticDef_1930 (c : CoreArithmeticNs2430 M) : ConvexMeasureNs1422 (primePrimeDef_4 P) R := (Z.coreArithmeticDef_1148 c).convexMeasureDef_74 (primePrimeDef_4 P) 0

theorem core_arithmetic_lt_lem_360 (c : CoreArithmeticNs2430 M) (s : OnePoint (PrimeZmodPrimeStruct P)) : (Z.coreArithmeticDef_1930 c).convex_measure_eq_lem_120 s = Z.coreArithmeticDef_1612 c (IsConvexMeasureExistsPred2 s) := by
  unfold coreArithmeticDef_1930
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1782]
  cases s <;> rfl

theorem core_arithmetic_eq_lem_5982 (c : CoreArithmeticNs2430 M) (s : OnePoint (PrimeZmodPrimeStruct P)) (z : R.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (Z.coreArithmeticDef_1930 c) = (Z.coreArithmeticDef_1148 c).convex_measure_le_lem_46 (matrixDef_26 s) z := by
  unfold coreArithmeticDef_1930
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1866, ideal_prime_eq_lem_2, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem core_arithmetic_le_lem_2444 (c : CoreArithmeticNs2430 M) : (Z.coreArithmeticDef_1930 c).ConvexMeasureNs310 ∧ (Z.coreArithmeticDef_1930 c).matrix_linear_le_lem_12 ≤ (Z.coreArithmeticDef_1148 c).matrix_linear_le_lem_12 := by
  have h := (Z.coreArithmeticDef_1148 c).convex_measure_le_lem_2638 (Λ := primePrimeDef_4 P) 0
  rw [ideal_prime_eq_lem_2, NNReal.coe_one, div_one] at h
  exact h

theorem convex_measure_ne_zero_lem_80 (s : OnePoint (PrimeZmodPrimeStruct P)) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  cases s <;> simp [IsConvexMeasureExistsPred2]

theorem core_arithmetic_ne_zero_lem_792 (c : CoreArithmeticNs2430 M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.coreArithmeticDef_1930 c).schemes_curves_eq_lem_2 = (c.convex_measure_eq_lem_120 p).schemes_curves_eq_lem_2 := by
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_6362 (Z.coreArithmeticDef_1930 c) OnePoint.infty, core_arithmetic_lt_lem_360]
  exact Z.core_arithmetic_eq_lem_11348 c (convex_measure_ne_zero_lem_80 _) hp

theorem core_arithmetic_eq_lem_15766 (c : CoreArithmeticNs2430 M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 c) = norm_integral_eq_of_measurable_lem (c.convex_measure_eq_lem_120 p) := by
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (Z.coreArithmeticDef_1930 c) OnePoint.infty]
  have h : norm_integral_eq_of_measurable_lem ((Z.coreArithmeticDef_1930 c).convex_measure_eq_lem_120 OnePoint.infty) ^ 2 = norm_integral_eq_of_measurable_lem (c.convex_measure_eq_lem_120 p) ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, ConvexMeasureNs1422.convex_measure_eq_lem_6362, Z.core_arithmetic_ne_zero_lem_792 c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end CoreArithmeticNs2216
end AnalyticZeroFree.Field
