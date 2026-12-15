module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesStatement2
public import Proofs.ZetaLSeries.ArtinDedekindLSeriesZetaLseriesLt
public import Proofs.ZetaLSeries.AnalyticZeroFreeRightHalfZero
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace ZetaLSeriesNs8

variable (K : Type) [Field K] [NumberField K]

theorem discr_abs_ne_zero_lem_4 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def discrDiffAbsDef (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem discr_diff_abs_eq_lem : Differentiable ℂ (discrDiffAbsDef K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (discr_abs_ne_zero_lem_4 K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem zeta_lseries_eq_zero_lem_2 : discrDiffAbsDef K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold discrDiffAbsDef
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem zeta_lseries_ne_zero_lem_12 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem discr_abs_ne_zero_lem_2 {s : ℂ} (hs : 0 < s.re) : discrDiffAbsDef K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => discr_abs_ne_zero_lem_4 K h.1
  unfold discrDiffAbsDef
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (zeta_lseries_ne_zero_lem_12 hs)))

end ZetaLSeriesNs8

open ZetaLSeriesNs8

theorem zeta_lseries_eq_lem_2 (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct) (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : Statement2 := by
  intro K _ _
  obtain ⟨ξ, h_diff_hyp_14, h_step_hyp_62314, hξ⟩ := IsConvexMeasureExistsPred82 K
  obtain ⟨W, h_nat_deg_eq_hyp, h_step_hyp_38784, h_nonempty_hyp_16⟩ := h_step_hyp_3308 K
  set H : ℂ → ℂ := fun s => ξ s * discrDiffAbsDef K s with hH
  have h_step_hyp_52890 : Differentiable ℂ H := h_diff_hyp_14.mul (discr_diff_abs_eq_lem K)
  have h_ne_zero_hyp_280 : H 0 = 0 := by simp [hH, zeta_lseries_eq_zero_lem_2]
  have h_le_hyp_12500 : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, h_ne_zero_hyp_280, sub_zero, sub_zero]
  have h_diff_on_diff_hyp_30 : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 h_step_hyp_52890.differentiableOn)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have h_ne_zero_hyp_1960 : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at h_ne_zero_hyp_1960
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => discr_abs_ne_zero_lem_4 K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos h_ne_zero_hyp_1960
    have hC := zeta_lseries_ne_zero_lem_12 h_ne_zero_hyp_1960
    rw [h_le_hyp_12500 s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold discrDiffAbsDef
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have h_analytic_hyp_30 : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := h_nat_deg_eq_hyp.analyticOnNhd hU
  have h_step_hyp_42240 : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    h_diff_on_diff_hyp_30.differentiableOn.analyticOnNhd hU
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [core_arithmetic_eq_of_has_deriv_lem_2 s hs, h_step_hyp_38784 s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    h_step_hyp_42240.eqOn_of_preconnected_of_eventuallyEq h_analytic_hyp_30 (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) matrix_linear_eq_of_mvpoly_poly_lem_12
  have coeff_ne_zero_of_val_lem : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact h_nonempty_hyp_16 s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [h_le_hyp_12500 s hs0, div_eq_zero_iff] at h
    have h_ne_zero_hyp_416 : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (discr_abs_ne_zero_lem_2 K hs)
      · exact absurd h hs0
    rw [h_le_hyp_12500 _ h1s]
    simp [hH, h_step_hyp_62314, h_ne_zero_hyp_416]
  refine ⟨dslope H 0, h_diff_on_diff_hyp_30, core_arithmetic_eq_of_has_deriv_lem_2, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (coeff_ne_zero_of_val_lem (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (coeff_ne_zero_of_val_lem s hgt)

end ArtinDedekindLSeries.WittSubspaceNs1140
