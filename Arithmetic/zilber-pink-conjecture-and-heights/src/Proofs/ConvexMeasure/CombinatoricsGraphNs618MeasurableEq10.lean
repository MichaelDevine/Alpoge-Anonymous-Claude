module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1850
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650

variable {p : ℕ} [Fact p.Prime]

private theorem measurable_eq_lem_10 : MeasurableSet (matrix_linear_eq_lem_80 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (convex_measure_subset_lem_40 (p := p)).1.1

theorem log_le_lem_1536 {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ matrix_linear_eq_lem_80 p, (g μ : ℝ) ≤ 1) : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) ≤ B * Real.log p := by
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have hc : ∫ _μ, B ∂zmodDef_38 p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228]
    ring
  unfold primeIntegralPrimeDef
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hB]

theorem convex_measure_eq_lem_4484 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g') := by
  unfold primeIntegralPrimeDef
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

private theorem integrable_eq_lem_56 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ)) (zmodDef_38 p) := by
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  obtain ⟨ArtinGaloisNs1484, hBf⟩ := hfb
  obtain ⟨CoreArithmeticNs1276, hBg⟩ := hgb
  have hm : Measurable fun μ => ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ) :=
    ((hf.indicator measurable_eq_lem_10).coe_nnreal_real).mul
      ((hg.indicator measurable_eq_lem_10).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((ArtinGaloisNs1484 : ℝ) * CoreArithmeticNs1276) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) ≤ ArtinGaloisNs1484 := by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have h2 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) ≤ CoreArithmeticNs1276 := by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem convex_measure_eq_of_measurable_lem_102 {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (h_exists_hyp_360 : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + f')) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f') (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) := by
  unfold primeIntegralPrimeDef
  rw [← integral_add (integrable_eq_lem_56 hf hg hfb hgb) (integrable_eq_lem_56 hf' hg h_exists_hyp_360 hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

private theorem convex_measure_eq_lem_6090 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c • f)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) = c * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

end AnalyticZeroFree.ConvexMeasureNs1850
