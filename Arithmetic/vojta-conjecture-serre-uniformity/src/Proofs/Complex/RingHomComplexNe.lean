module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3

@[expose] public section

namespace AuxNs3019

private lemma ne_of_complex_lem_13 {ω : ℂ} {t n : ℤ} (h_step_17356 : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * h_step_17356
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma ring_hom_complex_eq_lem_21 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma ring_hom_complex_eq_lem_17 {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem ring_hom_complex_ne_zero_lem_2 {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (h_step_17356 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_step_44489 : ∀ β ∈ aux_decl_480 L₁ L₂, β * ω ∈ aux_decl_480 L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ aux_decl_480 L₁ L₂) (h_step_31154 : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ aux_decl_480 L₁ L₂, τ β ∈ aux_decl_480 L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (aux_sym_8846 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ aux_decl_480 L₁ L₂, τ β = β) :
    ∃ x ∈ aux_decl_480 L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases aux_sym_3246 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, h_step_31154, fun τ hτ => aux_sym_8846 τ hτ (aux_sym_3246 τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at aux_sym_3246
  obtain ⟨τ₁, hτ₁, h_step_49231⟩ := aux_sym_3246
  have aux_sym_8036 := ne_of_complex_lem_13 h_step_17356 ht
  have h_step_53796 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left h_step_49231
  have aux_sym_4717 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ aux_decl_480 L₁ L₂, τ β = τ₁ β := by
    intro τ hτ h_step_53155 β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, h_step_53155, h_step_53796]
    have := aux_sym_8846 _ (ring_hom_complex_eq_lem_17 hτ (ring_hom_complex_eq_lem_21 hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ aux_decl_480 L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, h_step_53796, map_sub, map_intCast, h_step_53796]
      ring
    simpa using aux_sym_8846 _ (ring_hom_complex_eq_lem_17 hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ aux_decl_480 L₁ L₂, β + τ₁ β ∈ aux_decl_480 L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with h_step_53155 | h_step_53155
    · rw [map_add, aux_sym_8846 τ hτ h_step_53155 β hβ, aux_sym_8846 τ hτ h_step_53155 _ hβ']
    · rw [map_add, aux_sym_4717 τ hτ h_step_53155 β hβ, aux_sym_4717 τ hτ h_step_53155 _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have h_step_18208 := h_step_44489 β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ h_step_18208
    refine ⟨_, hmem, ?_, hfix⟩
    have h_step_34208 : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, h_step_34208, h_step_53796]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => aux_sym_8036 (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero h_step_31154 h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end AuxNs3019
