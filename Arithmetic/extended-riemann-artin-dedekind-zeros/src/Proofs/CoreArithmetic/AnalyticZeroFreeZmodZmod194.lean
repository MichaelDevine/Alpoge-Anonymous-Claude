module
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def zmodZmodDef_194 {q : ℕ} (Ω v : ℕ) (X : towerBound → ZMod q) : towerBound → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end AnalyticZeroFree
