module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoIntegralEq

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {n n' x y : FilteredRingGrading L}

theorem integral_eq_lem_20 (x y : FilteredRingGrading L) : (x ⊓ y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => min p.1 p.2 :=
  convex_measure_eq_lem_4284 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, convex_measure_eq_lem_2732, ← tendsto_eq_lem_66]
    congr 1
    ext p
    simp [Prod.le_def]

theorem integral_eq_lem_10 (x y : FilteredRingGrading L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂complex_analytic_eq_lem_698 x y = y.integrable_integral_eq_of_tendsto_lem - (x.convex_measure_eq_lem_126 r ⊓ y).integrable_integral_eq_of_tendsto_lem := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (complex_analytic_eq_lem_698 x y) :=
    ((integrable_eq_lem_210 x y).add (integrable_const r)).inf (integrable_eq_lem_126 x y)
  rw [integrable_integral_eq_lem_28 x y, integrable_integral_eq_of_tendsto_lem, integral_eq_lem_20, integral_map (by fun_prop) (by fun_prop), convex_measure_eq_lem_5954,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrable_eq_lem_126 x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem convex_measure_eq_lem_2700 (h : ConvexMeasureShiftNs n n') (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).integrable_integral_eq_of_tendsto_lem = (x ⊓ y).integrable_integral_eq_of_tendsto_lem + n.integrable_integral_eq_of_tendsto_lem := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((matrix_linear_subset_lem_60 inf_le_left le_rfl).trans_eq (h.convex_measure_eq_lem_4070 hx))
        ((matrix_linear_subset_lem_60 inf_le_right le_rfl).trans_eq (h.convex_measure_eq_lem_4070 hy))
    have := convex_measure_le_lem_610 le
    rw [convex_measure_eq_lem_1062, h.integrable_integral_eq_of_tendsto_lem] at this
    linarith
  · rw [← convex_measure_eq_lem_1062]
    exact convex_measure_le_lem_610 (le_inf (matrix_linear_subset_lem_60 inf_le_left le_rfl) (matrix_linear_subset_lem_60 inf_le_right le_rfl))

theorem convex_measure_eq_lem_3060 (hx : WittSubspacePointsNs4 n n' x) (r : ℝ) : WittSubspacePointsNs4 n n' (x.convex_measure_eq_lem_126 r) := fun a => hx (a - r)

theorem convex_measure_eq_lem_4290 (h : ConvexMeasureShiftNs n n') (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) :
    ((complex_analytic_eq_lem_698 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (complex_analytic_eq_lem_698 x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : FilteredRingGrading L, Integrable (fun t => t) ((complex_analytic_eq_lem_698 u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_eq_lem_210 u v).sub (integrable_eq_lem_126 u v))
  have cut : ∀ (u v : FilteredRingGrading L) (r : ℝ), ∫ t, max (t - r) 0 ∂((complex_analytic_eq_lem_698 u v).map fun q => q.1 - q.2) =
      u.integrable_integral_eq_of_tendsto_lem - (v.convex_measure_eq_lem_126 r ⊓ u).integrable_integral_eq_of_tendsto_lem := fun u v r => by
    rw [← integral_eq_lem_10, measurable_tendsto_mono_eq_lem v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine ConvexMeasureNs1162.convex_measure_eq_of_integrable_integral_lem_8 (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← convex_measure_eq_lem_6664, convex_measure_eq_lem_2700 h (convex_measure_eq_lem_3060 hy r) hx, convex_measure_eq_lem_1062]
  ring

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
