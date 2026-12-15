module

public import Proofs.ComplexAnalytic.ArtinDedekindLSeriesComplexAnalytic142
public import Proofs.ConvexMeasure.ConvexMeasureNs1062AbsEqIntegrable
public import Proofs.ConvexMeasure.ConvexMeasureNs1062LogCardAbs

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem ConvexMeasureNs50.convex_measure_prop_of_card_integral_lem (D : ConvexMeasureNs50 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.cardSumDef_6 σ ξ h (2 + t * I) =
      complexAnalyticDef_84 ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.cardSumDef_6 σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := complexAnalyticDef_84 ξ h 1 / Fintype.card G with hc
  have matrix_linear_exists_lem_288 : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.cardSumDef_6 σ ξ h s =
      ConvexMeasureNs1062.IsLogCardAbsLePred D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 det_eq_lem_132
    have h_ne_zero_hyp_1010 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold ConvexMeasureNs50.cardSumDef_6 ConvexMeasureNs1062.IsLogCardAbsLePred
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have h_step_hyp_45128 : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.cardSumDef_6 σ ξ h (x + t * I) =
      ConvexMeasureNs1062.IsLogCardAbsLePred D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine matrix_linear_exists_lem_288 _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, h_step_hyp_12300, hM⟩ := ConvexMeasureNs1062.integrable_integral_eq_lem_18
  obtain ⟨h_step_hyp_49376, h_step_hyp_59960, hH⟩ := ConvexMeasureNs1062.convex_measure_prop_of_integrable_integral_lem D σ hξ hh
  have e2 : ∫ t : ℝ, D.cardSumDef_6 σ ξ h (2 + t * I) =
      (∫ t : ℝ, ConvexMeasureNs1062.IsLogCardAbsLePred D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_step_hyp_49376 (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := h_step_hyp_45128 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have h_eq_hyp_7240 : ∫ t : ℝ, D.cardSumDef_6 σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, ConvexMeasureNs1062.IsLogCardAbsLePred D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_step_hyp_59960 (h_step_hyp_12300.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := h_step_hyp_45128 (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, h_eq_hyp_7240, hH]
  linear_combination c * hM

end ArtinDedekindLSeries
