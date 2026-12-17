import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6891

open Complex Set Filter Topology

noncomputable def aux_sym_10745 (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem eq_of_complex_lem_848 {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : aux_sym_10745 g s z = g z / s z := by
  simp [aux_sym_10745, h]

theorem deriv_eq_of_complex_lem_17 {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    aux_sym_10745 g s z = deriv g z / deriv s z := by
  simp [aux_sym_10745, h]

theorem eq_of_complex_lem_631 {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * aux_sym_10745 g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [eq_of_complex_lem_848 h]; field_simp

theorem complex_deriv_lem_129 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (aux_sym_6647 : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (aux_sym_10745 g s) z := by
  have h_step_28804 : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨h_step_5611, hds⟩ := aux_sym_6647 h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope h_step_28804).2 hg
    have aux_sym_4711 : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope h_step_28804).2 hs
    have h_step_8405 : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (aux_sym_4711.differentiableAt h_step_28804).continuousAt
    have aux_sym_398 : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne h_step_8405
    have heq : aux_sym_10745 g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [aux_sym_398] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [deriv_eq_of_complex_lem_17 h0, dslope_same, dslope_same]
      · have h_step_30585 : w - z ≠ 0 := sub_ne_zero.2 hwz
        have h_step_12413 : s w ≠ 0 := by
          intro h_step_12413; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, h_step_12413, h0]; simp
        rw [eq_of_complex_lem_848 h_step_12413, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, h_step_5611, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt h_step_28804).div (aux_sym_4711.differentiableAt h_step_28804) h_step_8405).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt h_step_28804).continuousAt
    have aux_sym_398 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : aux_sym_10745 g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [aux_sym_398] with w hw; rw [eq_of_complex_lem_848 hw]
    exact ((hg.differentiableAt h_step_28804).div (hs.differentiableAt h_step_28804) h0).congr_of_eventuallyEq heq

theorem complex_deriv_lem_83 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (aux_sym_6647 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (aux_sym_10745 g s) U :=
  fun z hz => (complex_deriv_lem_129 hU hg hs hz (aux_sym_6647 z hz)).differentiableWithinAt

theorem continuous_of_complex_deriv_lem_3 {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (aux_sym_3576 : ContinuousOn g F) (aux_sym_9897 : Continuous s)
    (aux_sym_6647 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (aux_sym_10745 g s) F := by
  intro z hz
  by_cases h_step_25586 : z ∈ U
  · exact (complex_deriv_lem_129 hU hg hs h_step_25586 (aux_sym_6647 z h_step_25586)).continuousAt.continuousWithinAt
  · have h0 := hout z hz h_step_25586
    have aux_sym_398 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := aux_sym_9897.continuousAt.eventually_ne h0
    have heq : aux_sym_10745 g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds aux_sym_398] with w hw; rw [eq_of_complex_lem_848 hw]
    exact ((aux_sym_3576 z hz).div aux_sym_9897.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (eq_of_complex_lem_848 h0)

theorem complex_of_deriv_continuous_lem {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (aux_sym_3576 : ContinuousOn g (closure U))
    (aux_sym_6647 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (aux_sym_10745 g s) U :=
  ⟨complex_deriv_lem_83 hU hg hs.differentiableOn aux_sym_6647,
    continuous_of_complex_deriv_lem_3 hU hg hs.differentiableOn aux_sym_3576 hs.continuous aux_sym_6647 hout⟩

end aux_sym_8266.aux_sym_6392.AuxNs6891
