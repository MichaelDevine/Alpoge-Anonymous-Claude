module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

def coreArithmeticDef_2066 (𝔟 : MatrixLinearNs1896 M) : ConvexMeasureNs1988 R := fun e => Z.red (𝔟.b e)

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
