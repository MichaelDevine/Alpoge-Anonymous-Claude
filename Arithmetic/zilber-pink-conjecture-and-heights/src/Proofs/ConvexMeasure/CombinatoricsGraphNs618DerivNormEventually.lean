module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1348
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem ConvexMeasureNs2250.deriv_norm_eventually_lem {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L')
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact ConvexMeasureNs878.sum_zmod_eq_lem_24 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end AnalyticZeroFree.Cone.ConvexMeasureNs1348
