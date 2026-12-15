import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology

noncomputable def mvpoly_poly_ne_zero_lem_320 (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem deriv_eq_zero_lem_118 {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : mvpoly_poly_ne_zero_lem_320 g s z = g z / s z := by
  simp [mvpoly_poly_ne_zero_lem_320, h]

theorem deriv_eq_lem_484 {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    mvpoly_poly_ne_zero_lem_320 g s z = deriv g z / deriv s z := by
  simp [mvpoly_poly_ne_zero_lem_320, h]

theorem diff_on_diff_deriv_ne_zero_lem {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * mvpoly_poly_ne_zero_lem_320 g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [deriv_eq_zero_lem_118 h]; field_simp

theorem diff_prop_of_diff_on_lem_6 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (witt_subspace_eq_zero_lem_174 : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (mvpoly_poly_ne_zero_lem_320 g s) z := by
  have h_eq_hyp_4974 : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨h_ne_zero_hyp_186, hds⟩ := witt_subspace_eq_zero_lem_174 h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope h_eq_hyp_4974).2 hg
    have core_arithmetic_eq_lem_10620 : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope h_eq_hyp_4974).2 hs
    have h_ne_zero_hyp_272 : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (core_arithmetic_eq_lem_10620.differentiableAt h_eq_hyp_4974).continuousAt
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne h_ne_zero_hyp_272
    have heq : mvpoly_poly_ne_zero_lem_320 g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [deriv_eq_lem_484 h0, dslope_same, dslope_same]
      · have h_step_hyp_34710 : w - z ≠ 0 := sub_ne_zero.2 hwz
        have h_step_hyp_14074 : s w ≠ 0 := by
          intro h_step_hyp_14074; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, h_step_hyp_14074, h0]; simp
        rw [deriv_eq_zero_lem_118 h_step_hyp_14074, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, h_ne_zero_hyp_186, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt h_eq_hyp_4974).div (core_arithmetic_eq_lem_10620.differentiableAt h_eq_hyp_4974) h_ne_zero_hyp_272).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt h_eq_hyp_4974).continuousAt
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : mvpoly_poly_ne_zero_lem_320 g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w hw; rw [deriv_eq_zero_lem_118 hw]
    exact ((hg.differentiableAt h_eq_hyp_4974).div (hs.differentiableAt h_eq_hyp_4974) h0).congr_of_eventuallyEq heq

theorem diff_on_diff_prop_lem_14 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (witt_subspace_eq_zero_lem_174 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (mvpoly_poly_ne_zero_lem_320 g s) U :=
  fun z hz => (diff_prop_of_diff_on_lem_6 hU hg hs hz (witt_subspace_eq_zero_lem_174 z hz)).differentiableWithinAt

theorem cont_prop_of_diff_on_diff_lem {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (constantH : ContinuousOn g F) (mvpoly_poly_supp_mem_lem_114 : Continuous s)
    (witt_subspace_eq_zero_lem_174 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (mvpoly_poly_ne_zero_lem_320 g s) F := by
  intro z hz
  by_cases h_mem_hyp_1992 : z ∈ U
  · exact (diff_prop_of_diff_on_lem_6 hU hg hs h_mem_hyp_1992 (witt_subspace_eq_zero_lem_174 z h_mem_hyp_1992)).continuousAt.continuousWithinAt
  · have h0 := hout z hz h_mem_hyp_1992
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := mvpoly_poly_supp_mem_lem_114.continuousAt.eventually_ne h0
    have heq : mvpoly_poly_ne_zero_lem_320 g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds matrix_linear_eq_of_mvpoly_poly_lem_12] with w hw; rw [deriv_eq_zero_lem_118 hw]
    exact ((constantH z hz).div mvpoly_poly_supp_mem_lem_114.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (deriv_eq_zero_lem_118 h0)

theorem core_arithmetic_prop_of_diff_on_diff_lem {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (constantH : ContinuousOn g (closure U))
    (witt_subspace_eq_zero_lem_174 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (mvpoly_poly_ne_zero_lem_320 g s) U :=
  ⟨diff_on_diff_prop_lem_14 hU hg hs.differentiableOn witt_subspace_eq_zero_lem_174,
    cont_prop_of_diff_on_diff_lem hU hg hs.differentiableOn constantH hs.continuous witt_subspace_eq_zero_lem_174 hout⟩

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012
