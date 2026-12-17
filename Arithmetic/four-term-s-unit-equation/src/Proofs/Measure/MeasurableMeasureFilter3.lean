module

public import Proofs.Measure.MeasurableMeasureIntegralDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6650
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [aux_sym_7861 L]

theorem of_measurable_lem_8 (C : AuxNs3234 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : aux_sym_6440 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.aux_decl_3 = C.ν.map g := aux_sym_6440.aux_eq_lem_9475 x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.measurable_fld_7 _ (hg measurableSet_Ici)).symm
  exact (law ▸ aux_sym_6440.aux_lem_10232 x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem eq_of_measurable_lem_26 (C : AuxNs3234 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : aux_sym_6440 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.aux_sym_5807 f = x ∧ C.aux_sym_5807 (-f) = x' := by
  have mem := of_measurable_lem_8 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, aux_sym_6440.ext (funext fun a => ?_), aux_sym_6440.ext (funext fun a => ?_)⟩
  · exact (C.aux_le_lem_9408 _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.aux_le_lem_9408 _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end aux_sym_4249.AuxNs6650
