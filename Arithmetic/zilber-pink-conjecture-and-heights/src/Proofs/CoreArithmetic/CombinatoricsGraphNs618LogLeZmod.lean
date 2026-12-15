module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem log_le_of_zmod_lem_8 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) (d : ℕ) :
    H (fun ω => (X ω).val / d) ≤ Real.log q := by
  have hL : Loc X := hX.1
  have h1 : H (fun ω => (X ω).val / d) ≤ H X := log_card_sum_le_lem_82 hL (by intro ω ω' h; simp only [h])
  have h2 : H X ≤ Real.log (Fintype.card (ZMod q)) := log_card_sum_le_lem_20 hL
  rw [ZMod.card] at h2
  exact h1.trans h2

end AnalyticZeroFree
