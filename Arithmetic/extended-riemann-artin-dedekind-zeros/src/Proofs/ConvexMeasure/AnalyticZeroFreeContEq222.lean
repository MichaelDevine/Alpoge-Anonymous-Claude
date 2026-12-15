module

public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLe608

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem cont_eq_lem_222 (G : ℝ → ℝ) (t : ℝ) :
    Continuous (fun σ : ℝ => IsIntegrableLtPred G σ t) := by
  unfold IsIntegrableLtPred
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    fun_prop
  · simp only [Set.indicator_of_notMem ht]
    exact continuous_const

theorem norm_abs_le_lem_146 (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 ≤ σ)
    (t : ℝ) : ‖IsIntegrableLtPred G σ t‖ ≤ |G 0| + L * |t| := by
  have h0 : 0 ≤ |G 0| + L * |t| := by positivity
  unfold IsIntegrableLtPred
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have core_arithmetic_eq_of_has_deriv_lem_2 : (-(σ : ℂ) * (t : ℂ)).re = -σ * t := by simp
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    have ht' : 0 < t := ht
    have h1 : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := abs_le_lem_608 hG ht'.le
    rw [abs_of_pos ht']
    calc |G t| * Real.exp (-σ * t) ≤ |G t| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |G 0| + L * t := by linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact h0

theorem tendsto_integral_eq_lem_6 (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ u : ℝ, IsIntegrableLtPred G σ (T - u) * convexMeasureDef_298 u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, IsIntegrableLtPred G 0 (T - u) * convexMeasureDef_298 u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => (|G 0| + L * |T|) * ‖convexMeasureDef_298 u‖ + L * (|u| * ‖convexMeasureDef_298 u‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((integrable_prop_lem_20 hG hσ).comp_sub_left T).aestronglyMeasurable.mul
      integrable_eq_lem_158.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall (fun u => ?_)
    rw [norm_mul]
    have h1 := norm_abs_le_lem_146 hG (le_of_lt hσ) (T - u)
    have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
    have h3 : 0 ≤ ‖convexMeasureDef_298 u‖ := norm_nonneg _
    have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  · exact (integrable_eq_lem_158.norm.const_mul _).add
      (integrable_norm_abs_eq_lem.const_mul _)
  · refine Eventually.of_forall (fun u => ?_)
    exact (((cont_eq_lem_222 G (T - u)).tendsto 0).mono_left
      nhdsWithin_le_nhds).mul_const _

theorem tendsto_integral_eq_of_cont_abs_lem_2 (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ ξ : ℝ, convexMeasureDef_678 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, convexMeasureDef_678 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I))) := by
  set K : Set ℂ := (fun z : ℝ × ℝ => (z.1 : ℂ) + 2 * π * z.2 * Complex.I) ''
    (Set.Icc 0 1 ×ˢ tsupport convexMeasureDef_678) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod cont_eq_lem_110).image (by fun_prop)
  have hKs : K ⊆ {s : ℂ | 0 ≤ s.re} := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz.1.1
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKs)
  have h_step_hyp_45128 : ∀ σ : ℝ, 0 ≤ σ → Continuous (fun ξ : ℝ => F (σ + 2 * π * ξ * Complex.I)) :=
    fun σ hσ => hF.comp_continuous (by fun_prop) (fun ξ => by simpa using hσ)
  have hint : Integrable (fun ξ : ℝ => B * ‖convexMeasureDef_678 ξ‖) :=
    convexMeasureDef_332.integrable.norm.const_mul B
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => B * ‖convexMeasureDef_678 ξ‖)
    ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((cont_eq_lem_196.mul (by fun_prop)).mul
      (h_step_hyp_45128 σ (le_of_lt hσ))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
    refine Eventually.of_forall (fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have he : (2 * π * (T * ξ) * Complex.I : ℂ).re = 0 := by simp
    rw [he, Real.exp_zero, mul_one]
    by_cases hξ : ξ ∈ tsupport convexMeasureDef_678
    · have hm : (σ : ℂ) + 2 * π * ξ * Complex.I ∈ K :=
        ⟨(σ, ξ), ⟨⟨le_of_lt hσ.1, le_of_lt hσ.2⟩, hξ⟩, rfl⟩
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _ hm) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hξ]
      simp
  · refine Eventually.of_forall (fun ξ => ?_)
    refine Tendsto.const_mul _ ?_
    have hmem : ((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I ∈ {s : ℂ | 0 ≤ s.re} := by simp
    have hc := (hF _ hmem).tendsto
    have mvpoly_poly_coeff_eq_lem_106 : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * π * ξ * Complex.I) (𝓝[>] 0)
        (𝓝[{s : ℂ | 0 ≤ s.re}] (((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simpa using le_of_lt hσ
    have h := hc.comp mvpoly_poly_coeff_eq_lem_106
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h

theorem convex_measure_prop_of_cont_abs_lem (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (h_deriv_sum_hyp_4 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) (T : ℝ) :
    ∫ u : ℝ, IsIntegrableLtPred G 0 (T - u) * convexMeasureDef_298 u =
      ∫ ξ : ℝ, convexMeasureDef_678 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I) := by
  refine tendsto_nhds_unique (tendsto_integral_eq_lem_6 hG T) ?_
  refine (tendsto_integral_eq_of_cont_abs_lem_2 hF T).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (convex_measure_prop_of_integral_lem_2 hG h_deriv_sum_hyp_4 hσ T).symm

theorem tendsto_integral_eq_lem (F : ℂ → ℂ) :
    Tendsto (fun T : ℝ => ∫ ξ : ℝ, convexMeasureDef_678 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
      F (2 * π * ξ * Complex.I)) atTop (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact
    (fun ξ : ℝ => convexMeasureDef_678 ξ * F (2 * π * ξ * Complex.I))).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr (fun T => ?_)
  simp only [Function.comp_apply]
  congr 1
  funext ξ
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  push_cast
  ring_nf

end AnalyticZeroFree
