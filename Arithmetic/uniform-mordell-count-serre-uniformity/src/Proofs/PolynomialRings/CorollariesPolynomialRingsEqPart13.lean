module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1684
public import Proofs.PolynomialRings.CorollariesCoeffEq720
public import Proofs.ComplexAnalytic.CorollariesTendsto2
public import Proofs.CoreArithmetic.CorollariesDerivEventually12
public import Proofs.MatrixLinear.CorollariesZetaLseries2Part2
public import Proofs.CoreArithmetic.CorollariesDerivEq168

namespace Corollaries

open PowerSeries Complex Filter Topology

public theorem polynomial_rings_eq_zero_lem_166 : IsMvpolyPolyPrimeNeZeroPred14 := by
  intro p j₀ u φ A hp h5 hu hφ hA IsPolyCoeffNatDegLePred6 witt_subspace_eq_zero_lem_174
  have prop_fld_236 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨_, _, _, h | h⟩ := hu
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := hu
    · have h4 : ((a : ℂ) + b * θ) ^ 4 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b * θ) * h1 + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
    · have core_arithmetic_eq_lem_23628 : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp core_arithmetic_eq_lem_23628
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, h_step_hyp_15398, diff_det_eq_of_matrix_lem_6, hg, hg0, hg1, hR, h_step_hyp_14068, prop_fld_1538, h_det_hyp_42, h_eq_hyp_9244,
    h_step_hyp_16080, h_mem_hyp_4124⟩ := deriv_eventually_of_prime_lem hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : polynomialRingsDef_410 a b c d τ₀ = 0 := by simp [polynomialRingsDef_410, h]
    rw [prop_fld_1538] at this
    simp [this] at h_step_hyp_15398
  have h_step_hyp_62242 : AnalyticAt ℂ (polynomialRingsDef_410 a b c d) τ₀ := by
    unfold polynomialRingsDef_410
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, h_ne_zero_hyp_1598, h_step_hyp_23498, h_step_hyp_20880⟩ :=
    deriv_eventually_lem_12 he hζ hg hg0 hg1 hR h_step_hyp_14068 h_step_hyp_62242 prop_fld_1538 h_eq_hyp_9244 h_step_hyp_16080
  rw [h_det_hyp_42] at h_step_hyp_23498
  have h_tendsto_hyp_146 : Tendsto (polynomialRingsDef_410 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [prop_fld_1538] using h_step_hyp_62242.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ) = j₀ + ψ (polynomialRingsDef_838 τ - j₀) := by
    filter_upwards [h_mem_hyp_4124, h_tendsto_hyp_146.eventually h_mem_hyp_4124, h_step_hyp_20880] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have h_step_hyp_55666 : polynomialRingsDef_838 τ₀ = j₀ := by
    rw [h_mem_hyp_4124.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, polynomialRingsDef_838 τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds h_mem_hyp_4124] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [diff_det_eq_of_matrix_lem_6]; exact_mod_cast hp.pos
  have h_eventually_hyp_212 := core_arithmetic_eventually_lem_102 h_step_hyp_15398 hpos h_step_hyp_55666 hψ hrel hnc
  have h_step_hyp_44144 := polynomial_rings_prop_of_deriv_lem_2 hψ h_ne_zero_hyp_1598 h_step_hyp_23498 h_eventually_hyp_212
  obtain rfl := core_arithmetic_eq_lem_17598 prop_fld_236 hu0 hφ h_step_hyp_44144
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := mvpoly_poly_eventually_lem_16 hψ witt_subspace_eq_zero_lem_174
  have h_cont_hyp_156 : ContinuousAt polynomialRingsDef_838 τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (h_mem_hyp_4124.mono fun τ h ↦ h.symm)
  have h_tendsto_hyp_10 : Tendsto (fun τ ↦ polynomialRingsDef_838 τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := h_cont_hyp_156.tendsto.sub_const (j₀ : ℂ)
    rwa [h_step_hyp_55666, sub_self] at this
  have h_mem_hyp_1406 : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A = 0 := by
    filter_upwards [h_tendsto_hyp_10.eventually matrix_linear_eq_of_mvpoly_poly_lem_12, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (complex_analytic_eq_zero_of_mvpoly_poly_lem_8 hp diff_det_eq_of_matrix_lem_6 IsPolyCoeffNatDegLePred6 h_step_hyp_15398 h_mem_hyp_1406)

end Corollaries
