module

public import Proofs.DedekindAndArtinZeroConditions
public import Proofs.NumberField.NumberFieldPlaceIdeal15
public import Proofs.NumberField.NumberFieldComplexDeriv3
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace aux_sym_10207.AuxNs6470

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace NumberFieldPlaceNs3

variable (K : Type) [Field K] [NumberField K]

theorem complex_ne_zero_lem_27 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def complexDef_304 (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem complex_deriv_lem_210 : Differentiable ℂ (complexDef_304 K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (complex_ne_zero_lem_27 K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem aux_eq_zero_lem_430 : complexDef_304 K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold complexDef_304
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem complex_ne_zero_lem_63 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem ne_zero_of_complex_lem_20 {s : ℂ} (hs : 0 < s.re) : complexDef_304 K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => complex_ne_zero_lem_27 K h.1
  unfold complexDef_304
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (complex_ne_zero_lem_63 hs)))

end NumberFieldPlaceNs3

open NumberFieldPlaceNs3

theorem aux_lem_1027 (aux_sym_5944 : numberFieldComplexDerivDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166) : numberFieldComplexDerivDef_5 := by
  intro K _ _
  obtain ⟨ξ, h_step_6483, h_step_55180, hξ⟩ := aux_sym_5944 K
  obtain ⟨W, h_step_2235, h_step_34266, h_step_19053⟩ := h_step_2868 K
  set H : ℂ → ℂ := fun s => ξ s * complexDef_304 K s with hH
  have h_step_46829 : Differentiable ℂ H := h_step_6483.mul (complex_deriv_lem_210 K)
  have h_step_8519 : H 0 = 0 := by simp [hH, aux_eq_zero_lem_430]
  have h_step_44884 : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, h_step_8519, sub_zero, sub_zero]
  have h_step_38057 : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 h_step_46829.differentiableOn)
  have aux_sym_8919 : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have h_step_52723 : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at h_step_52723
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => complex_ne_zero_lem_27 K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos h_step_52723
    have hC := complex_ne_zero_lem_63 h_step_52723
    rw [h_step_44884 s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold complexDef_304
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have h_step_42474 : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := h_step_2235.analyticOnNhd hU
  have h_step_37252 : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    h_step_38057.differentiableOn.analyticOnNhd hU
  have aux_sym_398 : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [aux_sym_8919 s hs, h_step_34266 s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    h_step_37252.eqOn_of_preconnected_of_eventuallyEq h_step_42474 (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) aux_sym_398
  have aux_sym_8036 : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact h_step_19053 s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [h_step_44884 s hs0, div_eq_zero_iff] at h
    have h_step_12211 : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (ne_zero_of_complex_lem_20 K hs)
      · exact absurd h hs0
    rw [h_step_44884 _ h1s]
    simp [hH, h_step_55180, h_step_12211]
  refine ⟨dslope H 0, h_step_38057, aux_sym_8919, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (aux_sym_8036 (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (aux_sym_8036 s hgt)

end aux_sym_10207.AuxNs6470
