module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

private theorem convex_measure_le_lem_272 (p : ℕ) (f g : ℝ → ℝ≥0) (μ : ℝ) :
    ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ) ^ 2 ≤ ((f μ : ℝ) - g μ) ^ 2 := by
  by_cases hm : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hm]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hm, sq_nonneg]

private theorem integral_le_of_measurable_prime_lem (p : ℕ) [Fact p.Prime] {f g : ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (hf : Measurable f) (hg : Measurable g) (hC : ∀ μ, f μ ≤ C ∧ g μ ≤ C)
    (hs : ∀ μ, (f μ ≠ 0 ∨ g μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) ≤
      ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) - g μ) ^ 2 / μ := by
  set G : ℝ → ℝ := fun μ => ((f μ : ℝ) - g μ) ^ 2 / μ with hG
  have h_measurable_hyp_90 : Measurable G := by
    exact ((hf.coe_nnreal_real.sub hg.coe_nnreal_real).pow_const 2).div measurable_id
  have witt_subspace_eq_zero_lem_174 : ∀ μ ∉ Set.Icc lo hi, G μ = 0 := by
    intro μ hμ
    have h1 : f μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inl h))
    have h2 : g μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inr h))
    simp [hG, h1, h2]
  have h_step_hyp_31806 : Integrable G := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ witt_subspace_eq_zero_lem_174
    refine Measure.integrableOn_of_bounded (M := C ^ 2 / lo) (by simp) h_measurable_hyp_90.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with μ hμ
    have h_lt_hyp_1674 : 0 < μ := lt_of_lt_of_le hlo hμ.1
    have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) ≤ f μ := (f μ).coe_nonneg
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).coe_nonneg
    have hfC : (f μ : ℝ) ≤ C := (hC μ).1
    have h_poly_hyp_80 : (g μ : ℝ) ≤ C := (hC μ).2
    have habs : |(f μ : ℝ) - g μ| ≤ C := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hsq : ((f μ : ℝ) - g μ) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) h_lt_hyp_1674.le)]
    calc ((f μ : ℝ) - g μ) ^ 2 / μ ≤ C ^ 2 / μ := div_le_div_of_nonneg_right hsq h_lt_hyp_1674.le
      _ ≤ C ^ 2 / lo := div_le_div_of_nonneg_left (sq_nonneg _) hlo hμ.1
  have h_le_hyp_3986 : PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((μ⁻¹).toNNReal : ENNReal)) := rfl
  have hdm : Measurable (fun μ : ℝ => (μ⁻¹).toNNReal) := measurable_inv.real_toNNReal
  unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4
  rw [h_le_hyp_3986, integral_withDensity_eq_integral_smul hdm]
  have hsub : Set.Ico (1 : ℝ) p ⊆ Set.Ioi 0 := fun μ hμ => lt_of_lt_of_le one_pos hμ.1
  calc ∫ μ in Set.Ico (1 : ℝ) p, (μ⁻¹).toNNReal • ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ) ^ 2
      ≤ ∫ μ in Set.Ico (1 : ℝ) p, G μ := by
        refine integral_mono_of_nonneg ?_ h_step_hyp_31806.integrableOn ?_
        · exact Filter.Eventually.of_forall fun μ => by
            dsimp only [Pi.zero_apply]
            rw [NNReal.smul_def, smul_eq_mul]; exact mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
          have h_lt_hyp_1674 : 0 < μ := hsub hμ
          rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.2 h_lt_hyp_1674.le), hG]
          simp only
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (convex_measure_le_lem_272 p f g μ) (inv_nonneg.2 h_lt_hyp_1674.le)
    _ ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ := by
        refine setIntegral_mono_set h_step_hyp_31806.integrableOn ?_ hsub.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
        exact div_nonneg (sq_nonneg _) (le_of_lt hμ)

theorem sum_integral_le_of_measurable_prime_lem (p n : ℕ) [Fact p.Prime] {a b : ℕ → ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) (hC : ∀ i μ, a i μ ≤ C ∧ b i μ ≤ C)
    (hs : ∀ i μ, (a i μ ≠ 0 ∨ b i μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    Cone.finrankSubmoduleLogDef p n a b ≤ ∑ i ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a i μ : ℝ) - b i μ) ^ 2 / μ := by
  unfold Cone.finrankSubmoduleLogDef
  exact Finset.sum_le_sum fun i _ => integral_le_of_measurable_prime_lem p hlo (ha i) (hb i) (hC i) (hs i)

end AnalyticZeroFree
