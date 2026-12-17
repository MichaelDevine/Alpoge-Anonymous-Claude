module
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5876

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {r n : ℕ}

def indicatorDef_2 (I : Set ℝ) (t : aux_decl_584 r) : aux_decl_584 r := fun i j => I.indicator (t i j)

theorem of_measurable_lem_37 {I : Set ℝ} (hI : MeasurableSet I) {t : aux_decl_584 r} (ht : auxDef_3059 n t) :
    auxDef_3059 n (indicatorDef_2 I t) := by
  intro i
  obtain ⟨hm, ⟨aux_sym_5701, h_step_14542⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨aux_sym_5701, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => h_step_14542 m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem measurable_lem_5 (a : ℝ) : MeasurableSet (auxDef_1974 a) :=
  measurableSet_le measurable_const measurable_id

theorem measurable_lem_78 {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (auxDef_12375 a B e) :=
  (hB.diff (measurable_lem_5 a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurable_lem_48 {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (iUnionDef_2 a lo B) :=
  ((measurable_lem_5 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_lem_78 hB e)).compl

end aux_sym_10207.AuxNs4689.AuxNs5876
