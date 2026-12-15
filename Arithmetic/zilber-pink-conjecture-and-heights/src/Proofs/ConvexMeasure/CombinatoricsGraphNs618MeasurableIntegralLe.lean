module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

theorem measurable_integral_le_lem : IsFiniteMeasure (zmodDef_38 p) := by
  constructor
  unfold zmodDef_38
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_prop_of_measurable_abs_lem_14 {f : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    Integrable (fun μ => (f μ : ℝ)) (zmodDef_38 p) := by
  haveI := measurable_integral_le_lem (p := p)
  obtain ⟨B, hB⟩ := hfb
  refine Integrable.mono' (integrable_const (B : ℝ)) hf.coe_nnreal_real.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  simpa using hB μ

theorem integrable_eq_of_measurable_lem_40 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => (f μ * g μ : ℝ)) (zmodDef_38 p) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have h := integrable_prop_of_measurable_abs_lem_14 (p := p) (hf.mul hg) ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa only [Pi.mul_apply, NNReal.coe_mul] using h

theorem sum_mem_of_measurable_lem_2 {κ : Type} (s : Finset κ) (w : κ → ℝ≥0) {h f : ℝ → ℝ≥0} {g : κ → ℝ → ℝ≥0}
    (hh : Measurable h) (h_step_hyp_32836 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : ∀ q ∈ s, Measurable (g q)) (hgb : ∀ q ∈ s, ∃ B : ℝ≥0, ∀ μ, g q μ ≤ B) :
    primeIntegralPrimeDef p h (f + ∑ q ∈ s, w q • g q) = primeIntegralPrimeDef p h f + ∑ q ∈ s, (w q : ℝ) * primeIntegralPrimeDef p h (g q) := by
  have hi : ∀ q ∈ s, Integrable (fun μ => (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) (zmodDef_38 p) :=
    fun q hq => (integrable_eq_of_measurable_lem_40 hh h_step_hyp_32836 (hg q hq) (hgb q hq)).const_mul _
  have e : primeIntegralPrimeDef p h (f + ∑ q ∈ s, w q • g q) =
      ∫ μ, ((h μ : ℝ) * (f μ : ℝ) + ∑ q ∈ s, (w q : ℝ) * ((h μ : ℝ) * (g q μ : ℝ))) ∂zmodDef_38 p := by
    unfold primeIntegralPrimeDef
    congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_sum,
      NNReal.coe_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, integral_add (integrable_eq_of_measurable_lem_40 hh h_step_hyp_32836 hf hfb) (integrable_finset_sum s hi),
    integral_finset_sum s hi]
  congr 1
  exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

theorem convex_measure_le_of_measurable_lem_28 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : primeIntegralPrimeDef p f g ≤ √(primeIntegralPrimeDef p f f) * √(primeIntegralPrimeDef p g g) := by
  haveI := measurable_integral_le_lem (p := p)
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have supp_coeff_eq_lem_2 : MemLp (fun μ => (f μ : ℝ)) (ENNReal.ofReal 2) (zmodDef_38 p) :=
    MemLp.of_bound hf.coe_nnreal_real.aestronglyMeasurable (A : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hA μ)
  have coreArithmeticDef_2634 : MemLp (fun μ => (g μ : ℝ)) (ENNReal.ofReal 2) (zmodDef_38 p) :=
    MemLp.of_bound hg.coe_nnreal_real.aestronglyMeasurable (B : ℝ)
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hB μ)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun μ => NNReal.coe_nonneg (f μ)) (ae_of_all _ fun μ => NNReal.coe_nonneg (g μ)) supp_coeff_eq_lem_2 coreArithmeticDef_2634
  have e : ∀ γ : ℝ → ℝ≥0, (∫ μ, (γ μ : ℝ) ^ (2 : ℝ) ∂zmodDef_38 p) ^ (1 / (2 : ℝ)) = √(primeIntegralPrimeDef p γ γ) := by
    intro γ
    rw [Real.sqrt_eq_rpow]
    congr 1
    unfold primeIntegralPrimeDef
    congr 1
    funext μ
    rw [Real.rpow_two, _root_.sq]
  rw [e f, e g] at key
  exact key

end AnalyticZeroFree.Cone.ConvexMeasureNs794.GeneralPosition
