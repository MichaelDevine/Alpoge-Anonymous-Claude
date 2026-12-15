module
public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime]

theorem log_eq_of_prime_lem_20 : zmodDef_38 p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.measurable_log_eq_lem (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem log_eq_lem_138 : IsFiniteMeasure (zmodDef_38 p) :=
  ⟨by rw [log_eq_of_prime_lem_20]; exact ENNReal.ofReal_lt_top⟩

theorem log_eq_lem_228 : (zmodDef_38 p).real Set.univ = Real.log p := by
  rw [Measure.real, log_eq_of_prime_lem_20, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end AnalyticZeroFree.ConvexMeasureNs60
