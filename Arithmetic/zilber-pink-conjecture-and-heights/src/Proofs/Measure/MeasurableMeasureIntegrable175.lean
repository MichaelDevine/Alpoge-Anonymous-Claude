module
public import Proofs.Measure.MeasurableMeasureIntegrable153

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_2555 : IsFiniteMeasure (measureEnnrealDef p) := by
  constructor
  unfold measureEnnrealDef
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_of_measurable_lem_12 {f : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    Integrable (fun μ => (f μ : ℝ)) (measureEnnrealDef p) := by
  haveI := aux_lem_2555 (p := p)
  obtain ⟨B, hB⟩ := hfb
  refine Integrable.mono' (integrable_const (B : ℝ)) hf.coe_nnreal_real.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  simpa using hB μ

theorem integrable_of_measurable_nnreal_lem_14 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => (f μ * g μ : ℝ)) (measureEnnrealDef p) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have h := integrable_of_measurable_lem_12 (p := p) (hf.mul hg) ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa only [Pi.mul_apply, NNReal.coe_mul] using h

theorem sum_eq_of_measurable_nnreal_lem {κ : Type} (s : Finset κ) (w : κ → ℝ≥0) {h f : ℝ → ℝ≥0} {g : κ → ℝ → ℝ≥0}
    (hh : Measurable h) (h_step_28942 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : ∀ q ∈ s, Measurable (g q)) (hgb : ∀ q ∈ s, ∃ B : ℝ≥0, ∀ μ, g q μ ≤ B) :
    integralPrimeNnrealDef p h (f + ∑ q ∈ s, w q • g q) = integralPrimeNnrealDef p h f + ∑ q ∈ s, (w q : ℝ) * integralPrimeNnrealDef p h (g q) := by
  have hi : ∀ q ∈ s, Integrable (fun μ => (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) (measureEnnrealDef p) :=
    fun q hq => (integrable_of_measurable_nnreal_lem_14 hh h_step_28942 (hg q hq) (hgb q hq)).const_mul _
  have e : integralPrimeNnrealDef p h (f + ∑ q ∈ s, w q • g q) =
      ∫ μ, ((h μ : ℝ) * (f μ : ℝ) + ∑ q ∈ s, (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) ∂measureEnnrealDef p := by
    unfold integralPrimeNnrealDef
    congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_sum,
      NNReal.coe_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, integral_add (integrable_of_measurable_nnreal_lem_14 hh h_step_28942 hf hfb) (integrable_finset_sum s hi),
    integral_finset_sum s hi]
  congr 1
  exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

theorem le_of_measurable_nnreal_lem_5 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : integralPrimeNnrealDef p f g ≤ √(integralPrimeNnrealDef p f f) * √(integralPrimeNnrealDef p g g) := by
  haveI := aux_lem_2555 (p := p)
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have aux_sym_2417 : MemLp (fun μ => (f μ : ℝ)) (ENNReal.ofReal 2) (measureEnnrealDef p) :=
    MemLp.of_bound hf.coe_nnreal_real.aestronglyMeasurable (A : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hA μ)
  have aux_sym_9945 : MemLp (fun μ => (g μ : ℝ)) (ENNReal.ofReal 2) (measureEnnrealDef p) :=
    MemLp.of_bound hg.coe_nnreal_real.aestronglyMeasurable (B : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hB μ)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun μ => NNReal.coe_nonneg (f μ)) (ae_of_all _ fun μ => NNReal.coe_nonneg (g μ)) aux_sym_2417 aux_sym_9945
  have e : ∀ γ : ℝ → ℝ≥0, (∫ μ, (γ μ : ℝ) ^ (2 : ℝ) ∂measureEnnrealDef p) ^ (1 / (2 : ℝ)) = √(integralPrimeNnrealDef p γ γ) := by
    intro γ
    rw [Real.sqrt_eq_rpow]
    congr 1
    unfold integralPrimeNnrealDef
    congr 1
    funext μ
    rw [Real.rpow_two, _root_.sq]
  rw [e f, e g] at key
  exact key

end aux_sym_9833.Cone.AuxNs2527.AuxStruct27
