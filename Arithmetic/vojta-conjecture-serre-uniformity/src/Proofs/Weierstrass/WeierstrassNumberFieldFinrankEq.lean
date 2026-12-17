module
public import Proofs.Weierstrass.WeierstrassMatrixRingHomIff
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEq3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem7
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomMem
public import Proofs.Weierstrass.WeierstrassComplexEq5
public import Proofs.NumberField.NumberFieldPolyMatrix21
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Weierstrass.WeierstrassLinIndepRingHomIff
public import Proofs.Complex.ComplexLt
public import Proofs.Norm.RingHomComplexNormEq
public import Proofs.Weierstrass.WeierstrassMatrixZmodNe
public import Proofs.Weierstrass.WeierstrassMatrixRingHomEq
public import Proofs.Weierstrass.WeierstrassMatrixRingHomEq2
public import Proofs.Complex.RingHomComplexNe
public import Proofs.Weierstrass.WeierstrassNumberFieldLinearMapEq
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe51
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEq
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe9

@[expose] public section

namespace AuxNs3019

open Module

private theorem ring_hom_complex_eq_of_weierstrass_lem {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem ring_hom_complex_eq_lem_21 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem eq_of_weierstrass_ring_hom_lem_12 {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    aux_sym_4971 (W.map f) = f (aux_sym_4971 W) := by
  simp only [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem of_weierstrass_number_field_lem_3 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18)
    (hS : weierstrassNumberFieldFinrankDef_39) (h_step_10666 : matrixDetComplexDef_44) (aux_sym_5952 : auxDef_3268) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (h_step_37040 : 144 * 480 * finrank ℚ F + 1 < p) (hcong : auxDef_14281 W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : weierstrassComplexDef_10 (W₁.map σ) L₁)
    (hL₂ : weierstrassComplexDef_10 (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ aux_decl_480 L₁ L₂) (hα0 : α ≠ 0)
    (aux_sym_7610 : ¬ weierstrassRingHomComplexDef_4 W₁ σ) : weierstrassRingHomComplexDef_5 W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, h_step_2733, h_step_17356, ht, h_step_6962⟩ :=
    complex_lt_lem_23 (ne_of_weierstrass_ring_hom_lem hL₁ aux_sym_7610)
  have h_step_44489 : ∀ β ∈ aux_decl_480 L₁ L₂, β * ω ∈ aux_decl_480 L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (h_step_2733 z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := ring_hom_zmod_eq_of_weierstrass_lem hU hF W₁ W₂ hΔ₁ h_step_12010 σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ aux_decl_480 L₁ L₂, τ β ∈ aux_decl_480 L₁ L₂ := fun τ hτ β hβ ↦
    mem_of_ring_hom_complex_lem_27 (τ := τ) hF (ring_hom_complex_eq_of_weierstrass_lem W₁ hτ) (ring_hom_complex_eq_of_weierstrass_lem W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ h_step_17356
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - h_step_17356
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, aux_sym_6804, h_step_28292⟩ := complex_lt_lem_32 h_step_6962 hα hα0
  have aux_sym_5102 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ aux_decl_480 L₁ L₂, τ β = u * β := fun τ hτ h_step_53155 ↦
    complex_eq_of_ring_hom_lem_6 hα hα0 aux_sym_6804 h_step_28292 τ h_step_53155 (hH τ hτ)
      (hH τ.symm (ring_hom_complex_eq_lem_21 hτ))
  obtain ⟨h_step_12225, h_step_52931⟩ := eq_of_weierstrass_complex_lem_12 hF hL₁ hL₁ h_step_2733
  have hN := ne_of_weierstrass_zmod_lem hF hL₁ he₁ h_step_17356 ht h_step_6962 h_step_52931
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ aux_decl_480 L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (aux_sym_8733 _ L₁ z) = aux_sym_8733 _ L₂ (β * z)) →
        ∃ a b : ZMod p, weierstrassMatrixZmodDef e₁ e₂ Ψ = a • 1 + b • weierstrassMatrixZmodDef e₁ e₁ h_step_12225
  ·
    have hp3 : 3 ≤ p := by omega
    have aux_sym_8846 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ aux_decl_480 L₁ L₂, τ β = β := by
      intro τ hτ h_step_53155
      obtain ⟨u, hu, huH⟩ := aux_sym_5102 τ hτ h_step_53155
      exact eq_of_ring_hom_zmod_lem_4 hF hL₁ hL₂ hp3 he₁ he₂ h_step_2733 h_step_52931 hA τ
        (ring_hom_complex_eq_of_weierstrass_lem W₁ hτ) (ring_hom_complex_eq_of_weierstrass_lem W₂ hτ) (hc τ _ _ hτ) h_step_53155 hα hα0 hu huH
    obtain ⟨x, hx, hx0, h_step_53012⟩ := ring_hom_complex_ne_zero_lem_2 σ h_step_17356 ht h_step_44489 hα hα0 hH hω aux_sym_8846
    have halg : IsAlgebraic ℚ x :=
      aux_lem_24699 hU hF F W₁ W₂ σ x hΔ₁ h_step_12010 ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (mem_of_number_field_ring_hom_lem_3 σ halg h_step_53012)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, h_step_48360, hX⟩ := hA
    have h_step_5131 : IsAlgebraic ℚ α :=
      aux_lem_24699 hU hF F W₁ W₂ σ α hΔ₁ h_step_12010 ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ h_step_53155
      obtain ⟨u, hu, huH⟩ := aux_sym_5102 τ hτ h_step_53155
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, h_step_30404, h_step_43807, h_step_45491, h_step_36712, h_step_28169⟩ := intermediate_field_lem_22 σ h_step_17356 h_step_5131 h12
    have : NumberField K := @NumberField.mk _ _ inferInstance h_step_30404
    let f : F →+* K := σ.codRestrict K h_step_45491
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ aux_decl_480 L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, h_step_45491 x⟩
      have h_step_53155 : τ ω = ω := hK ⟨ω, h_step_36712⟩
      have h_step_41725 : τ α = α := hK ⟨α, h_step_28169⟩
      obtain ⟨u, -, huH⟩ := aux_sym_5102 τ hτ h_step_53155
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (h_step_41725.trans (one_mul α).symm))
      exact ⟨hτ, h_step_53155, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have h_step_5657 : weierstrassZmodDef_2 (W₁.map f) p :=
      of_weierstrass_number_field_lem_4 hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, h_step_53155, h_step_8829⟩ := hfix τ hK
        exact ring_hom_zmod_eq_lem hF hL₁ hL₂ he₁ he₂ h_step_2733 h_step_52931 hN hβ₁ h_step_48360 hX τ h
          (ring_hom_complex_eq_of_weierstrass_lem W₂ hτ) (hc τ _ _ hτ) h_step_53155 (h_step_8829 β₁ hβ₁)
    have h_step_47578 : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (aux_sym_4971 (W₁.map f)) := by
      rw [eq_of_weierstrass_ring_hom_lem_12]
      exact (of_weierstrass_number_field_lem_11 h_step_10666 aux_sym_5952 W₁ σ hL₁ aux_sym_7610).map f.toIntAlgHom
    have hle := finrank_le_of_weierstrass_number_field_lem_7 hS (W₁.map f) h_step_47578 hp hj h_step_5657
    omega

end AuxNs3019
