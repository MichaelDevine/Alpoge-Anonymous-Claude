module
public import Proofs.CoreArithmetic.FieldPrimePrime4
public import Proofs.ConvexMeasure.FieldConvexMeasureEqPart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026 Filter

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem sum_le_lem_1394 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (s : OnePoint (PrimeZmodPrimeStruct P)) (y : M.F) :
    ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 ((Z.coreArithmeticDef_1930 D.matrixLinearDef_38).convex_measure_eq_lem_120 s) (Z.primeDef_126 y) := by
  rw [Z.core_arithmetic_lt_lem_360]
  exact Z.sum_le_lem_520 D (convex_measure_ne_zero_lem_80 s) y

theorem sum_le_lem_56 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (y : M.F) :
    ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (Z.coreArithmeticDef_1930 D.matrixLinearDef_38) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 P) (Z.primeDef_126 y)) := by
  haveI : Infinite (OnePoint (PrimeZmodPrimeStruct P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (ConvexMeasureNs1422.tendsto_eq_lem_522 (Z.coreArithmeticDef_1930 D.matrixLinearDef_38) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 P) (Z.primeDef_126 y)))
    (Eventually.of_forall fun s => ?_)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  exact Z.sum_le_lem_1394 D s y

end CoreArithmeticNs2216
end AnalyticZeroFree.Field
