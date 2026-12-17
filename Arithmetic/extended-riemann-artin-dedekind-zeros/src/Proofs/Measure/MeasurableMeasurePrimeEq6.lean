module
public import Proofs.Measure.MeasurableMeasureIntegralEq46

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_9833.AuxNs257
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime]

theorem log_eq_lem_106 : measureEnnrealDef p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (aux_sym_4249.aux_sym_1256.AuxNs6342.measure_log_eq_lem (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem aux_lem_18775 : IsFiniteMeasure (measureEnnrealDef p) :=
  ⟨by rw [log_eq_lem_106]; exact ENNReal.ofReal_lt_top⟩

theorem log_eq_lem_102 : (measureEnnrealDef p).real Set.univ = Real.log p := by
  rw [Measure.real, log_eq_lem_106, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end aux_sym_9833.AuxNs257
