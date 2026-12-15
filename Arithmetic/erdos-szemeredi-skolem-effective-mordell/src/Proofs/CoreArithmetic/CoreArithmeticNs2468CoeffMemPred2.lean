module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
open NumberField Neron Dual

def IsCoeffMemPred2 : Prop := ConvexMeasureNs1966 → IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g)
  (O : Subalgebra (𝓞 L) K), CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) → IsSmoothPlace L O →
    (∀ c : L, algebraMap L K c ∈ O) → RegularOn L (O : Set K) (m.primeSpectrumCoeffDef L K)

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
