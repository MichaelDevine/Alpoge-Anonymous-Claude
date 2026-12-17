module
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasurableMeasurePrimeEq6
public import Proofs.Measure.MeasurableMeasureIntegralLt7
public import Proofs.Measure.MeasurePrimeNnreal9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5703
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime]

private theorem measurable_lem_4 : MeasurableSet (aux_decl_165 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (aux_lem_31020 (p := p)).1.1

theorem le_of_nnreal_lem_186 {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ aux_decl_165 p, (g μ : ℝ) ≤ 1) : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) ≤ B * Real.log p := by
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have hc : ∫ _μ, B ∂measureEnnrealDef p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, aux_sym_9833.AuxNs257.log_eq_lem_102]
    ring
  unfold integralPrimeNnrealDef
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hB]

theorem eq_of_nnreal_lem_327 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f') (aux_sym_9833.aux_sym_23 p g') := by
  unfold integralPrimeNnrealDef
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

private theorem integrable_lem_26 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ)) (measureEnnrealDef p) := by
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  obtain ⟨aux_sym_5171, hBf⟩ := hfb
  obtain ⟨aux_sym_3305, hBg⟩ := hgb
  have hm : Measurable fun μ => ((aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ) :=
    ((hf.indicator measurable_lem_4).coe_nnreal_real).mul
      ((hg.indicator measurable_lem_4).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((aux_sym_5171 : ℝ) * aux_sym_3305) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (aux_sym_9833.aux_sym_23 p f μ : ℝ) ≤ aux_sym_5171 := by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have h2 : (aux_sym_9833.aux_sym_23 p g μ : ℝ) ≤ aux_sym_3305 := by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem of_measurable_nnreal_lem_22 {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (h_step_44789 : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f + f')) (aux_sym_9833.aux_sym_23 p g) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f') (aux_sym_9833.aux_sym_23 p g) := by
  unfold integralPrimeNnrealDef
  rw [← integral_add (integrable_lem_26 hf hg hfb hgb) (integrable_lem_26 hf' hg h_step_44789 hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

private theorem eq_of_nnreal_lem_431 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c • f)) (aux_sym_9833.aux_sym_23 p g) = c * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

end aux_sym_9833.AuxNs5703
