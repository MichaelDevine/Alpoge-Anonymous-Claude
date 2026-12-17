module
public import Proofs.Derivation.DerivationPowerSeriesRingHom
public import Proofs.MvPolynomial.MvpolyPowerSeriesMatrixEq
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries13
public import Proofs.PowerSeries.PowerSeriesComplexAnalyticEqZero
public import Proofs.Polynomial.PolyPowerSeriesMatrix5
public import Proofs.PowerSeries.PowerSeriesComplexAnalyticEq

namespace AuxNs3019

open PowerSeries Complex Filter Topology

public theorem aux_lem_9126 : mvpolyPowerSeriesPrimeDef := by
  intro p j₀ u φ A hp h5 hu hφ hA aux_sym_8921 aux_sym_6647
  have aux_sym_1391 : j₀ = 0 ∨ j₀ = 1728 := by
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
    · have aux_sym_10106 : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp aux_sym_10106
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, h_step_13602, aux_sym_6395, hg, hg0, hg1, hR, h_step_12408, aux_sym_7333, h_step_19339, h_step_52882,
    h_step_14193, h_step_52986⟩ := aux_sym_8478 hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : aux_sym_3585 a b c d τ₀ = 0 := by simp [aux_sym_3585, h]
    rw [aux_sym_7333] at this
    simp [this] at h_step_13602
  have h_step_55108 : AnalyticAt ℂ (aux_sym_3585 a b c d) τ₀ := by
    unfold aux_sym_3585
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, h_step_43690, h_step_20810, h_step_18474⟩ :=
    complex_analytic_eq_zero_lem_4 he hζ hg hg0 hg1 hR h_step_12408 h_step_55108 aux_sym_7333 h_step_52882 h_step_14193
  rw [h_step_19339] at h_step_20810
  have h_step_54388 : Tendsto (aux_sym_3585 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [aux_sym_7333] using h_step_55108.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      aux_sym_7319 (aux_sym_3585 a b c d τ) = j₀ + ψ (aux_sym_7319 τ - j₀) := by
    filter_upwards [h_step_52986, h_step_54388.eventually h_step_52986, h_step_18474] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have h_step_49293 : aux_sym_7319 τ₀ = j₀ := by
    rw [h_step_52986.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, aux_sym_7319 τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds h_step_52986] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [aux_sym_6395]; exact_mod_cast hp.pos
  have h_step_51180 := aux_sym_8978 h_step_13602 hpos h_step_49293 hψ hrel hnc
  have h_step_38998 := aux_sym_2385 hψ h_step_43690 h_step_20810 h_step_51180
  obtain rfl := aux_sym_7580 aux_sym_1391 hu0 hφ h_step_38998
  have aux_sym_398 := aux_sym_4201 hψ aux_sym_6647
  have h_step_33107 : ContinuousAt aux_sym_7319 τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (h_step_52986.mono fun τ h ↦ h.symm)
  have h_step_6533 : Tendsto (fun τ ↦ aux_sym_7319 τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := h_step_33107.tendsto.sub_const (j₀ : ℂ)
    rwa [h_step_49293, sub_self] at this
  have h_step_17180 : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![aux_sym_7319 τ, aux_sym_7319 (aux_sym_3585 a b c d τ)] A = 0 := by
    filter_upwards [h_step_6533.eventually aux_sym_398, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (aux_sym_2865 hp aux_sym_6395 aux_sym_8921 h_step_13602 h_step_17180)

end AuxNs3019
