module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1160

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def zmodDef_196 {G : Type} {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N N₁ : ℕ) (γ : G → MatrixLinearNs2330 𝓔 N)
    (D : ZmodStruct6 G κ m → ZMod N₁) : G → MatrixLinearNs2330 𝓔 N :=
  fun g => zmodDef_64 (γ g) fun β : MatrixLinearNs1586 κ m => D ((g, β.1), β.2)

end ConvexMeasureNs1160

end ArtinDedekindLSeries.MatrixLinearNs28
