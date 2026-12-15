module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasure508

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_le_lem_3818 (β : ℝ) (r : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) : convexMeasureDef_380 β r l ≤ 1 := by
  unfold convexMeasureDef_380
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold convexMeasureDef_276
  exact_mod_cast (show convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_68 β r + 2 * r by omega)

theorem convex_measure_prop_lem_1406 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : TensorLiouvilleNs16 y S Λ e) :
    TensorLiouvilleNs16 (artinGaloisDef_42 (β := β) y) S ((convexMeasureDef_68 β r + 1) * Λ) ((convexMeasureDef_68 β r + 1) * e) := by
  have hl : ∀ l : Fin (convexMeasureDef_68 β r + 1), TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (convexMeasureDef_380 β r l) y) S Λ e := fun l => by
    have ht : ((convexMeasureDef_380 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast convex_measure_le_lem_3818 β r l
    exact convex_measure_prop_lem_278 (convex_measure_prop_lem_350 _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := convex_measure_prop_lem_508 hl
  push_cast at hp
  exact convex_measure_prop_lem_1650 _ hp

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584
