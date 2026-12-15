module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1482

def polynomial_rings_mem_lem_2 (xH xU abelianHeightsDef_238 : ℝ) : ℝ := max (min xH 1 + min xU 1 + min abelianHeightsDef_238 1 - 2) 0

theorem convex_measure_le_lem_4320 (xH xU abelianHeightsDef_238 : ℝ) : 0 ≤ polynomial_rings_mem_lem_2 xH xU abelianHeightsDef_238 := le_max_right _ _

theorem convex_measure_le_lem_4146 (xH xU abelianHeightsDef_238 : ℝ) : polynomial_rings_mem_lem_2 xH xU abelianHeightsDef_238 ≤ 1 := by
  unfold polynomial_rings_mem_lem_2
  refine max_le ?_ zero_le_one
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_right abelianHeightsDef_238 1]

theorem convex_measure_le_lem_346 {xH : ℝ} (h : xH ≤ 0) (xU abelianHeightsDef_238 : ℝ) : polynomial_rings_mem_lem_2 xH xU abelianHeightsDef_238 ≤ 0 := by
  unfold polynomial_rings_mem_lem_2
  refine max_le ?_ le_rfl
  linarith [min_le_left xH 1, min_le_right xU 1, min_le_right abelianHeightsDef_238 1]

theorem convex_measure_le_lem_1020 (xH : ℝ) {xU : ℝ} (h : xU ≤ 0) (abelianHeightsDef_238 : ℝ) : polynomial_rings_mem_lem_2 xH xU abelianHeightsDef_238 ≤ 0 := by
  unfold polynomial_rings_mem_lem_2
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_left xU 1, min_le_right abelianHeightsDef_238 1]

theorem convex_measure_le_lem_4354 (xH xU : ℝ) {abelianHeightsDef_238 : ℝ} (h : abelianHeightsDef_238 ≤ 0) : polynomial_rings_mem_lem_2 xH xU abelianHeightsDef_238 ≤ 0 := by
  unfold polynomial_rings_mem_lem_2
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_left abelianHeightsDef_238 1]

theorem integrable_measurable_eq_zero_lem {xH xU abelianHeightsDef_238 : ℝ} (hH : 1 ≤ xH) (hU : 1 ≤ xU) (hL : 1 ≤ abelianHeightsDef_238) : polynomial_rings_mem_lem_2 xH xU abelianHeightsDef_238 = 1 := by
  unfold polynomial_rings_mem_lem_2
  rw [min_eq_right hH, min_eq_right hU, min_eq_right hL]
  norm_num

theorem integrable_integral_le_of_measurable_lem {lo hi de : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_lt_hyp_1444 : de ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : Measurable f) (matrix_linear_le_lem_662 : ∀ μ, 0 < μ → 0 ≤ f μ ∧ f μ ≤ 1)
    (hout : ∀ μ, 0 < μ → μ ∉ Set.Ioo lo hi → f μ = 0)
    (core_arithmetic_prop_lem_2620 : ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), f μ = 0) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) ∧ ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ 3 * de := by
  have hhi : 0 < hi := hlo.trans hlh
  have h_lt_hyp_1710 : 0 < 1 - de := by linarith
  have hB0 : 0 < hi * (1 - de) := mul_pos hhi h_lt_hyp_1710
  set A := Set.Icc lo (lo * (1 + de)) with hA
  set B := Set.Icc (hi * (1 - de)) hi with hB
  set g : ℝ → ℝ := fun μ => A.indicator (fun _ => 1 / lo) μ + B.indicator (fun _ => 1 / (hi * (1 - de))) μ
    with hg
  have hgA : Integrable (A.indicator fun _ => 1 / lo) :=
    (integrableOn_const (s := A) (C := 1 / lo) (by simp [hA, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgB : Integrable (B.indicator fun _ => 1 / (hi * (1 - de))) :=
    (integrableOn_const (s := B) (C := 1 / (hi * (1 - de))) (by simp [hB, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgi : Integrable g := hgA.add hgB
  have hg0 : ∀ μ, 0 ≤ g μ := by
    intro μ
    simp only [hg]
    have := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de))) (fun _ _ => (one_div_pos.2 hB0).le) μ
    linarith
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ μ, 0 < μ → 0 ≤ f μ / μ ∧ f μ / μ ≤ g μ := by
    intro μ hμ
    obtain ⟨core_arithmetic_eq_zero_lem_46, hf1⟩ := matrix_linear_le_lem_662 μ hμ
    refine ⟨div_nonneg core_arithmetic_eq_zero_lem_46 hμ.le, ?_⟩
    by_cases hfz : f μ = 0
    · rw [hfz, zero_div]
      exact hg0 μ
    have hIoo : μ ∈ Set.Ioo lo hi := by
      by_contra hc
      exact hfz (hout μ hμ hc)
    have hnot : μ ∉ Set.Icc (lo * (1 + de)) (hi * (1 - de)) := fun hc => hfz (core_arithmetic_prop_lem_2620 μ hc)
    obtain ⟨hl, hh⟩ := hIoo
    have h_ne_zero_hyp_1368 := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have h_deg_ne_hyp := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de)))
      (fun _ _ => (one_div_pos.2 hB0).le) μ
    simp only [hg]
    rcases lt_or_ge μ (lo * (1 + de)) with h | h
    · have hmem : μ ∈ A := ⟨hl.le, h.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / lo := by
        rw [div_le_div_iff₀ hμ hlo]
        nlinarith
      linarith
    · have h' : hi * (1 - de) < μ := by
        by_contra hc
        exact hnot ⟨h, not_lt.1 hc⟩
      have hmem : μ ∈ B := ⟨h'.le, hh.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / (hi * (1 - de)) := by
        rw [div_le_div_iff₀ hμ hB0]
        nlinarith
      linarith
  have hfm : Measurable fun μ => f μ / μ := hf.div measurable_id
  have hfi : IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
    refine Integrable.mono' hgi.restrict hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    obtain ⟨h0, h1⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 μ hμ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  refine ⟨hfi, ?_⟩
  have s1 : ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ ∫ μ in Set.Ioi (0 : ℝ), g μ :=
    setIntegral_mono_on hfi hgi.integrableOn measurableSet_Ioi fun μ hμ => (supp_coeff_le_of_mvpoly_poly_lem_80 μ hμ).2
  have s2 : ∫ μ in Set.Ioi (0 : ℝ), g μ ≤ ∫ μ, g μ :=
    setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have witt_subspace_eq_lem_2272 : ∫ μ, g μ = (lo * (1 + de) - lo) * (1 / lo) + (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) := by
    simp only [hg]
    rw [integral_add hgA hgB, integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by nlinarith), Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul, smul_eq_mul]
  have witt_subspace_eq_lem_3180 : (lo * (1 + de) - lo) * (1 / lo) = de := by field_simp; ring
  have witt_subspace_le_lem_560 : (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) = de / (1 - de) := by field_simp; ring
  have core_arithmetic_eq_lem_5898 : de / (1 - de) ≤ 2 * de := by
    rw [div_le_iff₀ h_lt_hyp_1710]
    nlinarith
  linarith

end AnalyticZeroFree.ConvexMeasureNs1482
