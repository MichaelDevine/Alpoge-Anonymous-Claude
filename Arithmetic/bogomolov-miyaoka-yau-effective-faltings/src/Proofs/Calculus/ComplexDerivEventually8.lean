import Mathlib

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116.AuxNs3344.AuxNs1215.ComplexDerivNs9

theorem complex_deriv_of_continuous_lem_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (aux_sym_5406 : ∀ ξ ∈ O, h ξ ^ m = G ξ) (aux_sym_8036 : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have h_step_34844 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply aux_sym_8036 ξ hξ
    rw [← aux_sym_5406 ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have aux_sym_6653 : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero h_step_34844 (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse aux_sym_6653
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have aux_sym_398 : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ aux_sym_6653 ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← aux_sym_5406 ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ aux_sym_6653) (G ξ) := by
    have := (hd.to_localInverse aux_sym_6653).hasDerivAt.differentiableAt
    rwa [aux_sym_5406 ξ hξ] at this
  have h_step_43943 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ h_step_43943).congr_of_eventuallyEq aux_sym_398).differentiableWithinAt

end aux_sym_5167.aux_sym_7962.aux_sym_116.AuxNs3344.AuxNs1215.ComplexDerivNs9
