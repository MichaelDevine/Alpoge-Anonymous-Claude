module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2146
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_prop_of_measurable_abs_lem_2 (C : ConvexMeasureNs992 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : FilteredRingGrading L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have e : C.ν.map g = x.schemes_curves_eq_lem_2 := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.measurable_eq_fld_4 {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← FilteredRingGrading.convex_measure_eq_lem_1800] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := FilteredRingGrading.measurable_prod_mem_lem x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem convex_measure_eq_of_measurable_abs_lem_2 (C : ConvexMeasureNs992 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : FilteredRingGrading L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.core_arithmetic_eq_of_matrix_lem_476 f = x ∧ C.core_arithmetic_eq_of_matrix_lem_476 (-f) = x' := by
  have hL := convex_measure_prop_of_measurable_abs_lem_2 C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact FilteredRingGrading.ext (funext fun a => (C.abs_le_of_measurable_lem_14 _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact FilteredRingGrading.ext (funext fun a => (C.abs_le_of_measurable_lem_14 _ hg.neg hn a).trans (h a).2)

end PlacedTensorLiouville.ConvexMeasureNs2146
