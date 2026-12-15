module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.FieldIdealPrimeEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs230
open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_le_lem_48 (p : CoreArithmeticNs226 L) : 1 ≤ artinGaloisDef_1386 p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (card_lt_of_ideal_prime_lem (RingHom.ker p.1.ι) (prime_mem_lem_20 p.1.ι)).1

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs230
