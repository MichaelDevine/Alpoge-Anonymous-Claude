module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_854 (p : CoreArithmeticNs226 L) {w : CombinatoricsGraphNs232 L} {N : ℕ} (Z : towerBound → convexMeasureDef_696 w.D N) : towerBound → PrimeZmodPrimeStruct p.1.P :=
  fun o => p.1.ι (w.artinGaloisDef_1058 1 Z o)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
