module
public import Proofs.CoreArithmetic.FieldPrimePrime4
public import Proofs.ConvexMeasure.FieldCardNe40

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem sum_le_lem_868 (c : CoreArithmeticNs2430 M) (V : Finset (OnePoint (PrimeZmodPrimeStruct P))) (q : ℕ) :
    (Z.coreArithmeticDef_1930 c).matrix_linear_le_lem_12 + ∑ x ∈ V, Z.CoreArithmeticNs28 c x q ≤ c.matrix_linear_le_lem_12 := by
  have h1 := Z.ArtinGaloisNs1000 c V q
  have h2 := (Z.core_arithmetic_le_lem_2444 c).2
  linarith

theorem core_arithmetic_le_lem_2352 (c : CoreArithmeticNs2430 M) : (Z.coreArithmeticDef_1930 c).matrix_linear_le_lem_12 ≤ c.matrix_linear_le_lem_12 := by
  simpa using Z.sum_le_lem_868 c ∅ 0

end CoreArithmeticNs2216
end AnalyticZeroFree.Field
