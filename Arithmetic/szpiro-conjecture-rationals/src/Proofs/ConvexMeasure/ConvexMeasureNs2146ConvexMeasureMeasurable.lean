module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2146
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_prop_of_measurable_abs_lem_2 (C : ConvexMeasureNs992 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : FilteredRingGrading L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.schemes_curves_eq_lem_2 = C.ν.map g := FilteredRingGrading.convex_measure_eq_lem_4284 x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.measurable_eq_fld_4 _ (hg measurableSet_Ici)).symm
  exact (law ▸ FilteredRingGrading.measurable_prod_mem_lem x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem convex_measure_eq_of_measurable_abs_lem_2 (C : ConvexMeasureNs992 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : FilteredRingGrading L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.core_arithmetic_eq_of_matrix_lem_476 f = x ∧ C.core_arithmetic_eq_of_matrix_lem_476 (-f) = x' := by
  have mem := convex_measure_prop_of_measurable_abs_lem_2 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, FilteredRingGrading.ext (funext fun a => ?_), FilteredRingGrading.ext (funext fun a => ?_)⟩
  · exact (C.abs_le_of_measurable_lem_14 _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.abs_le_of_measurable_lem_14 _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end PlacedTensorLiouville.ConvexMeasureNs2146
