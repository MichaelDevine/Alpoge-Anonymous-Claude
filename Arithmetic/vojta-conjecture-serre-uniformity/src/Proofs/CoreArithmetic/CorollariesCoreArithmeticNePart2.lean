module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76

@[expose] public section

namespace Corollaries

private lemma core_arithmetic_ne_lem_178 {ω : ℂ} {t n : ℤ} (h_step_hyp_19594 : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * h_step_hyp_19594
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma abelian_heights_eq_lem_1926 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma core_arithmetic_eq_lem_12052 {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem core_arithmetic_prop_lem_1238 {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (h_step_hyp_19594 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_mem_hyp_3422 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, β * ω ∈ convexMeasureDef_76 L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ convexMeasureDef_76 L₁ L₂) (h_ne_zero_hyp_1132 : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β ∈ convexMeasureDef_76 L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (matrixLinearDef_1304 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = β) :
    ∃ x ∈ convexMeasureDef_76 L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases core_arithmetic_eq_lem_7230 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, h_ne_zero_hyp_1132, fun τ hτ => matrixLinearDef_1304 τ hτ (core_arithmetic_eq_lem_7230 τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at core_arithmetic_eq_lem_7230
  obtain ⟨τ₁, hτ₁, h_step_hyp_55610⟩ := core_arithmetic_eq_lem_7230
  have coeff_ne_zero_of_val_lem := core_arithmetic_ne_lem_178 h_step_hyp_19594 ht
  have h_step_hyp_60794 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left h_step_hyp_55610
  have matrix_linear_mem_of_ideal_lem_42 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = τ₁ β := by
    intro τ hτ h_step_hyp_60050 β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, h_step_hyp_60050, h_step_hyp_60794]
    have := matrixLinearDef_1304 _ (core_arithmetic_eq_lem_12052 hτ (abelian_heights_eq_lem_1926 hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, h_step_hyp_60794, map_sub, map_intCast, h_step_hyp_60794]
      ring
    simpa using matrixLinearDef_1304 _ (core_arithmetic_eq_lem_12052 hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ convexMeasureDef_76 L₁ L₂, β + τ₁ β ∈ convexMeasureDef_76 L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with h_step_hyp_60050 | h_step_hyp_60050
    · rw [map_add, matrixLinearDef_1304 τ hτ h_step_hyp_60050 β hβ, matrixLinearDef_1304 τ hτ h_step_hyp_60050 _ hβ']
    · rw [map_add, matrix_linear_mem_of_ideal_lem_42 τ hτ h_step_hyp_60050 β hβ, matrix_linear_mem_of_ideal_lem_42 τ hτ h_step_hyp_60050 _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have h_step_hyp_20580 := h_mem_hyp_3422 β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ h_step_hyp_20580
    refine ⟨_, hmem, ?_, hfix⟩
    have h_step_hyp_38728 : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, h_step_hyp_38728, h_step_hyp_60794]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero h_ne_zero_hyp_1132 h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end Corollaries
