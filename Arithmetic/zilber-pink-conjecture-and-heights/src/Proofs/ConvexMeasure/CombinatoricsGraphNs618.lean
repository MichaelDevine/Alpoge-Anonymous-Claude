module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

instance h_step_hyp_25270 {σ σ' : Type} (q : σ → ℕ) (q' : σ' → ℕ) [∀ α, NeZero (q α)] [∀ β, NeZero (q' β)]
    (x : σ ⊕ σ') : NeZero (Sum.elim q q' x) := by
  cases x with
  | inl α => exact inferInstanceAs (NeZero (q α))
  | inr β => exact inferInstanceAs (NeZero (q' β))

end AnalyticZeroFree
