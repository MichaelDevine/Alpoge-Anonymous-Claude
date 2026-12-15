module
public import Proofs.CoreArithmetic.FieldCoreArithmeticLePart5

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

def coreArithmeticDef_2102 (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 R := MatrixLinearNs1896.gen (Z.coreArithmeticDef_2066 𝔟) (Z.core_arithmetic_le_lem_3256 𝔟)

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
