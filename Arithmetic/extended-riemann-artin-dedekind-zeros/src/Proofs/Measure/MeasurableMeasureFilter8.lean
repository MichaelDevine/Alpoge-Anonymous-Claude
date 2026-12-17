module

public import Proofs.Measure.MeasurableMeasureIntegrableDefs5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6650
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [aux_sym_7861 L]

theorem of_measurable_lem_8 (C : AuxNs3234 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : aux_sym_6440 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have e : C.ν.map g = x.aux_decl_3 := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.measurable_fld_7 {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← aux_sym_6440.aux_eq_lem_3850] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := aux_sym_6440.aux_lem_10232 x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem eq_of_measurable_lem_26 (C : AuxNs3234 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : aux_sym_6440 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.aux_sym_5807 f = x ∧ C.aux_sym_5807 (-f) = x' := by
  have hL := of_measurable_lem_8 C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact aux_sym_6440.ext (funext fun a => (C.aux_le_lem_9408 _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact aux_sym_6440.ext (funext fun a => (C.aux_le_lem_9408 _ hg.neg hn a).trans (h a).2)

end aux_sym_4249.AuxNs6650
