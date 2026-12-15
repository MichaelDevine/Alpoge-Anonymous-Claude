module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoIntegralEqPart2

@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs

open CoreArithmeticNs3666 FilteredRingGrading

variable {L : Type*} [CoreArithmeticExtendNs4 L] {n n' x y : FilteredRingGrading L}

theorem integral_eq_lem_20 (x y : FilteredRingGrading L) : (x ⊓ y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => min p.1 p.2 := by
  refine convex_measure_eq_lem_4284 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], tendsto_eq_lem_66]; rfl
theorem integral_eq_lem_10 (x y : FilteredRingGrading L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂complex_analytic_eq_lem_698 x y = y.integrable_integral_eq_of_tendsto_lem - (x.convex_measure_eq_lem_126 r ⊓ y).integrable_integral_eq_of_tendsto_lem := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (complex_analytic_eq_lem_698 x y) :=
    (convex_measure_eq_lem_464 x y).integrable one_le_two
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, integral_eq_lem_20, convex_measure_eq_lem_5954, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← convex_measure_eq_lem_2862 x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((convex_measure_eq_lem_2558 x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem convex_measure_eq_lem_2700 (h : ConvexMeasureShiftNs n n') (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).integrable_integral_eq_of_tendsto_lem = (x ⊓ y).integrable_integral_eq_of_tendsto_lem + n.integrable_integral_eq_of_tendsto_lem := by
  have e1 := convex_measure_le_lem_610 (le_inf (matrix_linear_subset_lem_60 inf_le_left le_rfl) (matrix_linear_subset_lem_60 inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := convex_measure_le_lem_610 (le_inf
    (by simpa [h.convex_measure_eq_lem_4070 hx] using matrix_linear_subset_lem_60 (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.convex_measure_eq_lem_4070 hy] using matrix_linear_subset_lem_60 (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [convex_measure_eq_lem_1062] at e1 e2; linarith [h.integrable_integral_eq_of_tendsto_lem]
theorem convex_measure_eq_lem_3060 (hx : WittSubspacePointsNs4 n n' x) (r : ℝ) : WittSubspacePointsNs4 n n' (x.convex_measure_eq_lem_126 r) :=
  fun a => hx (a - r)
theorem convex_measure_eq_lem_4290 (h : ConvexMeasureShiftNs n n') (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) :
    ((complex_analytic_eq_lem_698 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (complex_analytic_eq_lem_698 x y).map fun q => q.1 - q.2 := by
  rw [measurable_tendsto_mono_eq_lem (y ⊞₂ n), measurable_tendsto_mono_eq_lem y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : FilteredRingGrading L) : Integrable id ((complex_analytic_eq_lem_698 u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((convex_measure_eq_lem_464 u v).integrable one_le_two).sub ((convex_measure_eq_lem_2558 u v).integrable one_le_two))
  refine ConvexMeasureNs1162.convex_measure_eq_of_integrable_integral_lem_8 (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_eq_lem_10, integral_eq_lem_10, ← convex_measure_eq_lem_6664, convex_measure_eq_lem_2700 h (convex_measure_eq_lem_3060 hy r) hx,
    convex_measure_eq_lem_1062]; ring

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
