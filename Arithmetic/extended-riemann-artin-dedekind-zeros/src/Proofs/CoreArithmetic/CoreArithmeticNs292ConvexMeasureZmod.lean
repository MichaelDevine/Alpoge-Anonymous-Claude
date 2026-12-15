module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_prop_of_zmod_lem_218 {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : towerBound → 𝔅 → Γ}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (β : 𝔅) : MatrixLinearNs1134 fun ω => Z ω β :=
  ((convex_measure_iff_lem_316 (E := fun α ω => Z ω α)).1 IsConvexMeasureExistsPred82).1 β

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292

