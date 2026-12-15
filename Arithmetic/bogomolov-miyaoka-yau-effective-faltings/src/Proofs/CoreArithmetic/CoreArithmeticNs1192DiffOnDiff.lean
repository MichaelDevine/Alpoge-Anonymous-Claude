import Mathlib

open Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56.ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs1192

theorem diff_on_diff_prop_lem_28 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (deriv_coeff_nat_deg_le_lem_6 : ∀ ξ ∈ O, h ξ ^ m = G ξ) (coeff_ne_zero_of_val_lem : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have h_lt_hyp_1426 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem ξ hξ
    rw [← deriv_coeff_nat_deg_le_lem_6 ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have core_arithmetic_exists_lem_828 : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero h_lt_hyp_1426 (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse core_arithmetic_exists_lem_828
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ core_arithmetic_exists_lem_828 ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← deriv_coeff_nat_deg_le_lem_6 ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ core_arithmetic_exists_lem_828) (G ξ) := by
    have := (hd.to_localInverse core_arithmetic_exists_lem_828).hasDerivAt.differentiableAt
    rwa [deriv_coeff_nat_deg_le_lem_6 ξ hξ] at this
  have h_eq_hyp_7670 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ h_eq_hyp_7670).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12).differentiableWithinAt

end Arithmetic2.MilnorWood.CoreArithmeticNs56.ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs1192
