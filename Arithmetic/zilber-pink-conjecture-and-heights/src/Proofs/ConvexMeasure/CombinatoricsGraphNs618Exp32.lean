module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def CoreArithmeticNs2422.expDef_32 (g : CoreArithmeticNs2422) (L : ℕ) : ℝ := Real.exp (L * g.η)

def CoreArithmeticNs2422.convexMeasureDef_266 (g : CoreArithmeticNs2422) (L : ℕ) : ℝ := g.β * g.expDef_32 L

end AnalyticZeroFree
