module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConeAbsLe1556
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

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
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem zmod_eq_lem_1074 (E : towerBound → ZMod (p ^ n)) : zmodZmodDef p n ∘ E = E := by
  funext ω
  simp [zmodZmodDef]

theorem ConvexMeasureConeNs2.convex_measure_eq_of_zmod_lem_146 {E : towerBound → ZMod (p ^ n)} (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 E (primeZmodDef_20 S n a E) := by
  have h := (convex_measure_eq_lem_5850 S ha le_rfl hE).1
  rwa [zmod_eq_lem_1074] at h

theorem convex_measure_prop_of_zmod_lem_270 (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsConvexMeasureEqPred184 (absZmodDef_14 E₁ E₂ v) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  cases v with
  | infty => simp [absZmodDef_14, h.2]
  | coe s => simp [absZmodDef_14, h.1, h.2]

theorem convex_measure_prop_of_zmod_lem_210 (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsConvexMeasureEqPred184 (absZmodDef_26 (p := p) E₁ E₂ v) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  cases v with
  | infty => simp [absZmodDef_26, h.1]
  | coe s => simp [absZmodDef_26, h.2]

theorem ConvexMeasureConeNs2.convex_measure_prop_of_zmod_lem_134 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (v : OnePoint (ZMod p)) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (zmodDef_164 S n a c E₁ E₂ v) := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  exact ConvexMeasureNs1908.convex_measure_eq_lem_178 ((ConvexMeasureConeNs2.convex_measure_eq_of_zmod_lem_146 S ha hl.computable_eq_lem_10).mono (convex_measure_prop_of_zmod_lem_270 E₁ E₂ v))
    ((ConvexMeasureConeNs2.convex_measure_eq_of_zmod_lem_146 S hc hl.snd).mono (convex_measure_prop_of_zmod_lem_210 E₁ E₂ v))

end AnalyticZeroFree.Cone.ConvexMeasureNs1348
