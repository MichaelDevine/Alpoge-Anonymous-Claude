import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false
namespace MatrixLinearNs2372

open Filter Topology

private lemma matrix_linear_eq_zero_of_convex_lem {m : ℕ} {D : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    (hD : IsOpen D) (hc : Convex ℝ D) (hf : DifferentiableOn ℂ f D) {w : Fin m → ℂ} (hw : w ∈ D)
    (h0 : ∀ᶠ x in 𝓝 w, f x = 0) {w' : Fin m → ℂ} (hw' : w' ∈ D) : f w' = 0 := by
  set v := w' - w
  set γ : ℂ → (Fin m → ℂ) := fun t => w + t • v with hγ
  have h_step_hyp_3590 : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  set S := γ ⁻¹' D with hS
  have hSo : IsOpen S := hD.preimage h_step_hyp_3590
  have matrixLinearDef_1242 : IsLinearMap ℝ (fun t : ℂ => t • v) :=
    ⟨fun a b => add_smul a b v, fun c t => smul_assoc c t v⟩
  have hSc : Convex ℝ S := (hc.translate_preimage_right w).is_linear_preimage matrixLinearDef_1242
  have h_step_hyp_48054 : (0 : ℂ) ∈ S := by simpa [hS, hγ] using hw
  have h_mem_hyp_3632 : (1 : ℂ) ∈ S := by simpa [hS, hγ, v] using hw'
  have hgd : DifferentiableOn ℂ (f ∘ γ) S :=
    hf.comp ((differentiable_const _).add (differentiable_id.smul_const v)).differentiableOn
      (fun t ht => ht)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (f ∘ γ) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto γ (𝓝 0) (𝓝 w) := by simpa [hγ] using h_step_hyp_3590.tendsto 0
    exact ht.eventually h0
  have := (hgd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hSc.isPreconnected h_step_hyp_48054 matrix_linear_eq_of_mvpoly_poly_lem_12 h_mem_hyp_3632
  simpa [hγ, v] using this

theorem convex_measure_eq_zero_lem_822 : MatrixLinearNs224 := by
  intro m D f hD hc hf
  refine ⟨fun w hw h0 w' hw' => matrix_linear_eq_zero_of_convex_lem hD hc hf hw h0 hw', ?_⟩
  intro f' hf' mvpoly_poly_tot_deg_le_lem_206
  by_cases h : ∀ w ∈ D, f w = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨w₀, hw₀, coeff_ne_zero_of_val_lem⟩ := h
  have hcont : ContinuousAt f w₀ := (hf.differentiableAt (hD.mem_nhds hw₀)).continuousAt
  have h0 : ∀ᶠ x in 𝓝 w₀, f' x = 0 := by
    filter_upwards [hcont.eventually_ne coeff_ne_zero_of_val_lem, hD.mem_nhds hw₀] with x hx hxD
    exact (mul_eq_zero.mp (mvpoly_poly_tot_deg_le_lem_206 x hxD)).resolve_left hx
  exact Or.inr fun w' hw' => matrix_linear_eq_zero_of_convex_lem hD hc hf' hw₀ h0 hw'

end MatrixLinearNs2372
