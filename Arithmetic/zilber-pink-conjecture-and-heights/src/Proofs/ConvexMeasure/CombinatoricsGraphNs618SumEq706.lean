module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

theorem sum_eq_lem_706 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (θ : ℝ≥0) {E E' : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ (primeZmodDef_20 S n a E ⊞₂ primeZmodDef_20 S n c E') =
      primeZmodDef_20 S n (fun i μ => a i μ - θ) E ⊞₂ primeZmodDef_20 S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, convex_measure_eq_lem_2852]
    exact ConvexMeasureNs448.convex_measure_eq_zero_lem_516 S θ
  | succ j => exact ConvexMeasureNs448.convex_measure_eq_of_zmod_lem_58 S ha hc θ hE

end AnalyticZeroFree.Cone
