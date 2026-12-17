module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem AuxNs413.of_zmod_nnreal_lem_59 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W) (hp : 3 ≤ p)
    (h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (h_step_3152 : aux_sym_5666 p (aux_sym_23 p γ))
    {e : aux_sym_1797 → ZMod p} (he : AuxNs2909 e) : D.aux_sym_2265 (aux_sym_23 p γ) e = D.aux_sym_2265 γ e := by
  refine D.congr h_step_3152 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.aux_sym_3515 hp]
    unfold measureEnnrealDef
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.log_eq_zero_lem_7.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold aux_sym_23
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [h_step_41930, Set.indicator_of_mem hm]

end aux_sym_9833
