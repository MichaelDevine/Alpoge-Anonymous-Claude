import Proofs.General.AuxLemmas407

open scoped InnerProductSpace

namespace aux_sym_5167.AuxNs5459.SubmoduleComplexNs

theorem norm_le_of_submodule_complex_lem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : Submodule ℂ E) (x : E) (c : ℝ) (hc : 0 ≤ c) (h : ∀ w ∈ V, ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2) :
    ‖x - (Vᗮ.starProjection x)‖ ^ 2 ≤ c := by
  set u := x - Vᗮ.starProjection x with h_step_24134
  have hu : u ∈ Vᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have h_step_38448 : u ∈ V.topologicalClosure := by
    rwa [Submodule.orthogonal_orthogonal_eq_closure] at hu
  have h_step_10179 : IsClosed {w : E | ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have aux_sym_1520 : ‖⟪u, x⟫_ℂ‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
    have hsub : (V : Set E) ⊆ {w : E | ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2} := fun w hw => h w hw
    have := closure_minimal hsub h_step_10179
    exact this (by rw [← Submodule.topologicalClosure_coe]; exact h_step_38448)
  have h_step_32509 : ⟪u, Vᗮ.starProjection x⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem Vᗮ x) hu
  have h_step_54074 : ⟪u, x⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have : ⟪u, u⟫_ℂ = ⟪u, x⟫_ℂ - ⟪u, Vᗮ.starProjection x⟫_ℂ := by
      rw [h_step_24134, inner_sub_right]
    rw [h_step_32509, sub_zero] at this
    rw [← this, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [h_step_54074, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at aux_sym_1520
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · rw [← h0]; simpa using hc
  · have h2 : 0 < ‖u‖ ^ 2 := by positivity
    nlinarith
end aux_sym_5167.AuxNs5459.SubmoduleComplexNs
