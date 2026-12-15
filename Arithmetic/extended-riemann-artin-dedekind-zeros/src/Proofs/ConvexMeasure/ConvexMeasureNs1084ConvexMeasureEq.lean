module

public import Proofs.ConvexMeasure.ConvexMeasureDefsNsDefsConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1084

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_1490 {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : towerBound → Γ) :
    (log_card_sum_le_lem (fun _ => IsAbsIffPred10 (w := w) 1 f) n).Y X = (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o))
    rw [Nat.cast_zero, CoreArithmeticNs3666.zero_smul']
  | succ n ih =>
    show (log_card_sum_le_lem (fun _ => IsAbsIffPred10 (w := w) 1 f) n).Y X ⊞₂ (IsAbsIffPred10 (w := w) 1 f).Y X = _
    rw [ih, convex_measure_prop_lem_1630, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_mem_lem_142]
    push_cast
    rfl

theorem convex_measure_eq_lem_5822 {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    MatrixLinearExpansionNs (add (log_card_sum_le_lem (fun _ => IsAbsIffPred10 (w := w) 1 T) r) (IsAbsIffPred10 ρ₀ T)) (convexMeasureDef_880 ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((log_card_sum_le_lem (fun _ => IsAbsIffPred10 (w := w) 1 T) r).Y X ⊞₂ (IsAbsIffPred10 (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)) ≤ 0
  rw [convex_measure_eq_lem_1490, convex_measure_prop_lem_1630, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_mem_lem_142, dist_self]

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1084
