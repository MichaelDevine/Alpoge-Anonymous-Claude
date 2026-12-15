import Proofs.CoreArithmetic.CoreArithmeticNs328CoreArithmetic1390
import Proofs.CoreArithmetic.ArtinGaloisNs896CoreArithmeticNs1144

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs328
open PureShimura ArtinGaloisNs2270
def IsCoreArithmeticExistsPred346 (S : WittSubspaceNs1120) (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ContainsSpecialLinear R → PrimeStruct102 S D U₀ R → IsCoreArithmeticExistsPred366 S D R → ∃ c ≤ F R, coreArithmeticDef_1496 S D U₀ c
end PureShimuraBounds.CoreArithmeticNs328
