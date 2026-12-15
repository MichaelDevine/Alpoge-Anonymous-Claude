module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1982
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

theorem sum_le_lem_618 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, tensorLiouvilleDef_126 (f q) z ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 t f) z := by
  have key : ∀ l : List σ, (l.map fun q => tensorLiouvilleDef_126 (f q) z).sum ≤ tensorLiouvilleDef_126 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := convex_measure_le_lem_3684 z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [convex_measure_eq_lem_500 z (f q), convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z] at h
      linarith
  have e : ∑ q ∈ t, tensorLiouvilleDef_126 (f q) z = (t.toList.map fun q => tensorLiouvilleDef_126 (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.val_fld_2208 t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem convex_measure_prop_of_zmod_lem_32 (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsConvexMeasureEqPred184 (absZmodDef_14 E₁ E₂ v) (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ IsConvexMeasureEqPred184 (absZmodDef_26 E₁ E₂ v) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h <;> cases v <;>
    simp [absZmodDef_14, absZmodDef_26, h.1, h.2]

private theorem convex_measure_prop_of_zmod_lem_258 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs2 E (primeZmodDef_20 S n a E) := by
  have h := (convex_measure_eq_lem_5850 S ha le_rfl hE).1
  refine ConvexMeasureConeNs2.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem convex_measure_prop_of_zmod_lem_82 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) : ConvexMeasureConeNs14 (zmodDef_164 S n a c E₁ E₂ v) :=
  CoreArithmeticNs74.core_arithmetic_eq_lem_20798 (convex_measure_eq_lem_180 S ha) (convex_measure_eq_lem_180 S hc) (matrix_linear_prop_of_zmod_lem_22 hE v).1

omit [W.IsDense] in
theorem convex_measure_eq_lem_3286 [W.IsDense] {Γ Δ : Type} {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : ConvexMeasureConeNs14 x) (hx₁ : ConvexMeasureConeNs2 Z₁ x) (hy : ConvexMeasureConeNs2 Z₂ y) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 := by
  have h := (convex_measure_eq_lem_7626 hi hx CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170 (by rw [convex_measure_eq_lem_2852]; exact hx) hx₁ (Chain2.zmod_eventually_lem_12 Z₁) hy
    (Chain2.zmod_eventually_lem_12 Z₂)).1
  rw [convex_measure_eq_lem_2852] at h
  simpa [norm_integral_eq_of_measurable_lem] using h

end AnalyticZeroFree.Cone.ConvexMeasureNs1982
