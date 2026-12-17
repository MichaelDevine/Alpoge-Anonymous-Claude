module
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasurePrimeEq6
public import Proofs.Measure.MeasureZmodPrimeLe84
public import Proofs.Measure.MeasureMatrixZmod28

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasurableMeasureNs18
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime]

theorem le_of_nnreal_lem_186 {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) * g μ ≤ B) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) ≤ B * Real.log p := by
  haveI := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  unfold integralPrimeNnrealDef
  calc ∫ μ, ((aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ) ∂measureEnnrealDef p ≤ ∫ _μ, B ∂measureEnnrealDef p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [aux_sym_9833.aux_sym_23]
        by_cases h : μ ∈ aux_decl_165 p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, aux_sym_9833.AuxNs257.log_eq_lem_102, mul_comm]

theorem eq_of_nnreal_lem_249 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ aux_decl_165 p, f μ * g μ = f' μ * g' μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f') (aux_sym_9833.aux_sym_23 p g') := by
  unfold integralPrimeNnrealDef
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_sym_9833.aux_sym_23]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem eq_of_measurable_nnreal_lem_5 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (h_step_28942 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f + g)) (aux_sym_9833.aux_sym_23 p h) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p h) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p h) := by
  unfold integralPrimeNnrealDef
  rw [← integral_add (aux_sym_9833.Cone.aux_lem_509 (Cone.of_measurable_nnreal_lem_3 hf hfb).1 (Cone.of_measurable_nnreal_lem_3 hh h_step_28942).1)
    (aux_sym_9833.Cone.aux_lem_509 (Cone.of_measurable_nnreal_lem_3 hg hgb).1 (Cone.of_measurable_nnreal_lem_3 hh h_step_28942).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_sym_9833.aux_sym_23]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end aux_sym_9833.MeasurableMeasureNs18
