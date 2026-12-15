module
public import Proofs.CoreArithmetic.FieldCoreArithmetic1148
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart52
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart40
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem core_arithmetic_eq_lem_11348 (c : CoreArithmeticNs2430 M) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.coreArithmeticDef_1612 c p).schemes_curves_eq_lem_2 = (c.convex_measure_eq_lem_120 p').schemes_curves_eq_lem_2 := by
  refine FilteredRingGrading.convex_measure_eq_of_tendsto_lem_10 (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.coreArithmeticDef_1148 c).matrix_linear_eq_lem_9536 p).convexMeasureDef_370.step a) = val ((c.matrix_linear_eq_lem_9536 p').convexMeasureDef_370.step a)
  rw [ConvexMeasureRingNs.convex_measure_eq_lem_1106, ConvexMeasureRingNs.convex_measure_eq_lem_1106, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp']
  exact (Z.core_arithmetic_le_lem_3686 (c.deg a)).2.1

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
