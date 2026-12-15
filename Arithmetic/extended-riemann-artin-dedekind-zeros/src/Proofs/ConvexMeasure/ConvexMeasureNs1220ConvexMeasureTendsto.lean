module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CompMatrixEq1338

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ConvexMeasureNs1220

open PlacedTensorLiouville

theorem convex_measure_prop_of_tendsto_lem {T : Closed2} {x : ℕ → T.toConvexMeasureNs1682.X} {x₀ : T.toConvexMeasureNs1682.X}
    (hx : Tendsto x atTop (𝓝 x₀)) {φ : ℝ} (hb : ∀ k, T.Bounded2 (x k).pt.1 φ) :
    T.Bounded2 x₀.pt.1 φ := by
  have hd : Tendsto (fun k => ENNReal.ofReal (dist (x k) x₀)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)
  have hrel : ∀ k, T.rel (x k).pt.1 x₀.pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) ∧
      T.rel x₀.pt.1 (x k).pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) := fun k =>
    ⟨(ENNReal.le_ofReal_iff_toReal_le (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (x k).pt x₀.pt) dist_nonneg).mpr
        (Closed2.convex_measure_le_lem_418 (x k) x₀),
      (ENNReal.le_ofReal_iff_toReal_le (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem x₀.pt (x k).pt) dist_nonneg).mpr
        (by rw [dist_comm]; exact Closed2.convex_measure_le_lem_418 x₀ (x k))⟩
  constructor
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel (T.tensorPower φ T.o) x₀.pt.1
        ≤ T.rel (T.tensorPower φ T.o) (x k).pt.1 + T.rel (x k).pt.1 x₀.pt.1 :=
          CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
      _ = T.rel (x k).pt.1 x₀.pt.1 := by rw [T.convex_measure_eq_zero_lem_766 (hb k).1, zero_add]
      _ ≤ _ := (hrel k).1
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel x₀.pt.1 (T.tensorPower (-φ) T.o)
        ≤ T.rel x₀.pt.1 (x k).pt.1 + T.rel (x k).pt.1 (T.tensorPower (-φ) T.o) :=
          CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
      _ = T.rel x₀.pt.1 (x k).pt.1 := by rw [T.convex_measure_eq_zero_lem_766 (hb k).2, add_zero]
      _ ≤ _ := (hrel k).2

end ArtinDedekindLSeries.ArtinGaloisNs748.ConvexMeasureNs1220
