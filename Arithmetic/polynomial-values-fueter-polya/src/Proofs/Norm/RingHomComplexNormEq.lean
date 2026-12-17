module
public import Proofs.Topology.ComplexTendstoNhdsEqZero

@[expose] public section

namespace AuxNs3019

theorem complex_eq_of_ring_hom_lem_6 {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ aux_decl_480 L₁ L₂)
    (h_step_31154 : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (h_step_28292 : ∀ β ∈ aux_decl_480 L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (h_step_53155 : τ ω = ω)
    (h_step_8829 : ∀ β ∈ aux_decl_480 L₁ L₂, τ β ∈ aux_decl_480 L₁ L₂)
    (h_step_14949 : ∀ β ∈ aux_decl_480 L₁ L₂, τ.symm β ∈ aux_decl_480 L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ aux_decl_480 L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have h_step_46811 : τ β₀ ≠ 0 := fun h => h_step_31154 (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero h_step_46811 h_step_31154
  have h_step_16188 : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ h_step_31154]
  have h_step_34208 : ∀ β ∈ aux_decl_480 L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := h_step_28292 β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, h_step_53155, h_step_16188] at h1
    have aux_sym_6804 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ aux_sym_6804
    linear_combination h1 - u * hab
  have h_step_18067 : ∀ β ∈ aux_decl_480 L₁ L₂, u * β ∈ aux_decl_480 L₁ L₂ := fun β hβ =>
    h_step_34208 β hβ ▸ h_step_8829 β hβ
  have h_step_27632 : ∀ β ∈ aux_decl_480 L₁ L₂, u⁻¹ * β ∈ aux_decl_480 L₁ L₂ := by
    intro β hβ
    have hγ := h_step_14949 β hβ
    have h1 : β = u * τ.symm β := by rw [← h_step_34208 _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (eq_zero_of_complex_norm_lem_5 h_step_18067 h hβ₀ h_step_31154) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (eq_zero_of_complex_norm_lem_5 h_step_27632 h' hβ₀ h_step_31154) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have h_step_53213 : ∀ β ∈ aux_decl_480 L₁ L₂, (u + u⁻¹) * β ∈ aux_decl_480 L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (h_step_18067 β hβ) (h_step_27632 β hβ)
  obtain ⟨m, aux_sym_8919⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ aux_decl_480 L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ aux_decl_480 L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (h_step_53213 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (eq_zero_of_complex_norm_lem_5 hc hc1 hβ₀ h_step_31154)
    linarith
  have aux_sym_3668 : |(m : ℝ)| ≤ 2 := by
    rw [← aux_sym_8919, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 aux_sym_3668).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 aux_sym_3668).2
    exact_mod_cast this
  have h_step_30468 : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, aux_sym_8919]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, h_step_34208⟩
  interval_cases m
  · push_cast at h_step_30468
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h_step_30468)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at h_step_30468
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * h_step_30468
  · push_cast at h_step_30468
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * h_step_30468
  · push_cast at h_step_30468
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * h_step_30468
  · push_cast at h_step_30468
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h_step_30468)
    rw [sub_eq_zero.1 h1]
    norm_num

end AuxNs3019
