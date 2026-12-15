module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1582

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem convex_measure_le_of_disjoint_zmod_lem (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))) (X : towerBound → ∀ α, ZMod (Q' α))
    (A₁ A₂ : towerBound → ∀ α, ZMod (Q α)) (h₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₁)) (h₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₂)) {I I₁ : Finset CombinatoricsGraphNs16}
    (hd : Disjoint I I₁) (hI : DependsOn (mvpoly_poly_eq_lem_28 X A₁) (I : Set CombinatoricsGraphNs16)) (hI₁ : DependsOn A₂ (I₁ : Set CombinatoricsGraphNs16)) :
    dist (zmodDef_268 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₁)) ((wittSubspaceDef_20 Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (zmodDef_268 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₁)) (zmodDef_268 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set CombinatoricsGraphNs16) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := zmodDef_268 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₁) with hy₁
  set y₂ := zmodDef_268 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₂) with hy₂
  have hz₁ : (wittSubspaceDef_20 Q' v ρ₀ Y).Y X = absDef_484 X y₁ := matrix_linear_eq_lem_12342 (IsZmodZmodPropPred44 v ρ₀ Y) X A₁ h₁
  have hz₂ : (wittSubspaceDef_20 Q' v ρ₀ Y).Y X = absDef_484 X y₂ := matrix_linear_eq_lem_12342 (IsZmodZmodPropPred44 v ρ₀ Y) X A₂ h₂
  set z := (wittSubspaceDef_20 Q' v ρ₀ Y).Y X with hz
  have hb : absDef_310 I y₂ = z := by
    rw [hz₂]; exact convex_measure_eq_of_disjoint_lem_10 hd hX hI₁ (convex_measure_prop_of_zmod_lem_30 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₂) h₂)
  have hL : ConvexMeasureConeNs26 I y₁ := ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (convex_measure_prop_of_zmod_lem_30 v ρ₀ Y (mvpoly_poly_eq_lem_28 X A₁) h₁) hI
  have hK₁ := convex_measure_le_of_closed_lem (closed_disjoint_abs_exists_lem (X := w.A.M.F) I).1 (closed_disjoint_abs_exists_lem (X := w.A.M.F) I).2 y₂
  have hK := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (X := w.A.M.F) X).1 (closed_abs_eq_lem_2 (X := w.A.M.F) X).2 y₁
  have e1 : tensorLiouvilleDef_126 y₂ y₁ ≤ tensorLiouvilleDef_126 z y₁ := by
    have : tensorLiouvilleDef_126 y₂ y₁ ≤ tensorLiouvilleDef_126 (absDef_310 I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : tensorLiouvilleDef_126 y₁ z = norm_integral_eq_of_measurable_lem z ^ 2 := by
    have : tensorLiouvilleDef_126 y₁ (absDef_484 X y₁) = norm_integral_eq_of_measurable_lem (absDef_484 X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : norm_integral_eq_of_measurable_lem y₁ = norm_integral_eq_of_measurable_lem y₂ := matrix_linear_eq_lem_6050 (IsZmodZmodPropPred44 v ρ₀ Y) (mvpoly_poly_eq_lem_28 X A₁) (mvpoly_poly_eq_lem_28 X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, tensorLiouvilleDef_126 a b = tensorLiouvilleDef_126 b a := by
    intro a b; unfold tensorLiouvilleDef_126; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = norm_integral_eq_of_measurable_lem y₁ ^ 2 + norm_integral_eq_of_measurable_lem z ^ 2 - 2 * tensorLiouvilleDef_126 y₁ z := by unfold tensorLiouvilleDef_126; ring
  have d2 : dist y₁ y₂ ^ 2 = norm_integral_eq_of_measurable_lem y₁ ^ 2 + norm_integral_eq_of_measurable_lem y₂ ^ 2 - 2 * tensorLiouvilleDef_126 y₁ y₂ := by unfold tensorLiouvilleDef_126; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1582
