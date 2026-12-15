module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part3
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2112
import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l η' l' : ℝ} [W.IsDense]

theorem log_le_lem_14 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l)
    (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact CoreArithmeticNs74.convex_measure_prop_lem_1456 h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
