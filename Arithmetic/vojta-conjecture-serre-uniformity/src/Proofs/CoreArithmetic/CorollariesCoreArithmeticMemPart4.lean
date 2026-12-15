module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart24

@[expose] public section

namespace Corollaries

theorem core_arithmetic_mem_lem_286 {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ convexMeasureDef_76 L₁ L₂)
    (h_ne_zero_hyp_1132 : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (h_eq_hyp_4880 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (h_step_hyp_60050 : τ ω = ω)
    (h_step_hyp_10044 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β ∈ convexMeasureDef_76 L₁ L₂)
    (h_mem_hyp_1212 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ.symm β ∈ convexMeasureDef_76 L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have h_ne_zero_hyp_1740 : τ β₀ ≠ 0 := fun h => h_ne_zero_hyp_1132 (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero h_ne_zero_hyp_1740 h_ne_zero_hyp_1132
  have h_ne_zero_hyp_578 : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ h_ne_zero_hyp_1132]
  have h_step_hyp_38728 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := h_eq_hyp_4880 β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, h_step_hyp_60050, h_ne_zero_hyp_578] at h1
    have val_fld_4070 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ val_fld_4070
    linear_combination h1 - u * hab
  have h_mem_hyp_1464 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, u * β ∈ convexMeasureDef_76 L₁ L₂ := fun β hβ =>
    h_step_hyp_38728 β hβ ▸ h_step_hyp_10044 β hβ
  have h_eq_hyp_4772 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, u⁻¹ * β ∈ convexMeasureDef_76 L₁ L₂ := by
    intro β hβ
    have hγ := h_mem_hyp_1212 β hβ
    have h1 : β = u * τ.symm β := by rw [← h_step_hyp_38728 _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (core_arithmetic_eq_zero_of_norm_lem h_mem_hyp_1464 h hβ₀ h_ne_zero_hyp_1132) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (core_arithmetic_eq_zero_of_norm_lem h_eq_hyp_4772 h' hβ₀ h_ne_zero_hyp_1132) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have h_exp_le_hyp_142 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, (u + u⁻¹) * β ∈ convexMeasureDef_76 L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (h_mem_hyp_1464 β hβ) (h_eq_hyp_4772 β hβ)
  obtain ⟨m, core_arithmetic_eq_of_has_deriv_lem_2⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ convexMeasureDef_76 L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ convexMeasureDef_76 L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (h_exp_le_hyp_142 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (core_arithmetic_eq_zero_of_norm_lem hc hc1 hβ₀ h_ne_zero_hyp_1132)
    linarith
  have matrix_linear_eq_zero_lem_508 : |(m : ℝ)| ≤ 2 := by
    rw [← core_arithmetic_eq_of_has_deriv_lem_2, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 matrix_linear_eq_zero_lem_508).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 matrix_linear_eq_zero_lem_508).2
    exact_mod_cast this
  have h_step_hyp_34564 : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, core_arithmetic_eq_of_has_deriv_lem_2]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, h_step_hyp_38728⟩
  interval_cases m
  · push_cast at h_step_hyp_34564
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h_step_hyp_34564)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at h_step_hyp_34564
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * h_step_hyp_34564
  · push_cast at h_step_hyp_34564
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * h_step_hyp_34564
  · push_cast at h_step_hyp_34564
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * h_step_hyp_34564
  · push_cast at h_step_hyp_34564
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h_step_hyp_34564)
    rw [sub_eq_zero.1 h1]
    norm_num

end Corollaries
