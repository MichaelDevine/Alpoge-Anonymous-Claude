module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def zmodZmodDef_194 {q : ℕ} (Ω v : ℕ) (X : towerBound → ZMod q) : towerBound → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end AnalyticZeroFree
