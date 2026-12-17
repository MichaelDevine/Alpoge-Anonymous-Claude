module
public import Proofs.Weierstrass.WeierstrassMatrixZmodEqZero
public import Proofs.Weierstrass.WeierstrassRingHomComplexEq

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem iff_of_complex_lem_52 (hF : weierstrassComplexDef_18) (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) (he₁ : weierstrassZmodComplexDef_5 W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ aux_decl_480 L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have aux_sym_2955 : ∀ z, p • aux_sym_8733 W₁ L₁ z = aux_sym_8733 W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (complexDef_458 hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • aux_sym_8733 W₁ L₁ (ω / p) = 0 := by
      rw [aux_sym_2955, mul_div_cancel₀ _ hp0]
      exact (iff_of_complex_lem_109 hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, iff_of_complex_lem_109 hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := aux_surjective_lem_66 hF hL₁ (e₁ a)
    rw [← hz, aux_sym_2955, iff_of_complex_lem_109 hF hL₁] at hT
    rw [← hz, hΨ, iff_of_complex_lem_109 hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem ring_hom_complex_lem_6 (hF : weierstrassComplexDef_18) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : weierstrassComplexDef_10 W₁ L₁) (hL₂ : weierstrassComplexDef_10 W₂ L₂)
    (he₁ : weierstrassZmodComplexDef_5 W₁ p e₁) (he₂ : weierstrassZmodComplexDef_5 W₂ p e₂)
    (hcong : ∀ a b, auxDef_8265 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      auxDef_8265 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ aux_decl_480 L₁ L₂)
    {Ψ h_step_17131 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (β * z))
    (h_step_44832 : ∀ z, h_step_17131 (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (τ β * z)) :
    weierstrassMatrixZmodDef e₁ e₂ h_step_17131 * weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) hτ₁) =
      weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) hτ₁) * weierstrassMatrixZmodDef e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : weierstrassMatrixZmodDef e₂ e₂ (auxDef_8265 (τ : ℂ →+* ℂ) hτ₂) =
      weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (matrix_eq_of_zmod_lem_4 (e₁ := e₁) he₁
      (auxDef_8265 (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := matrix_eq_of_zmod_lem_4 (e₁ := e₂) he₂ (auxDef_8265 (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (auxDef_8265 (τ : ℂ →+* ℂ) hτ₂).comp Ψ = h_step_17131.comp (auxDef_8265 (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (ring_hom_complex_eq_of_weierstrass_lem_3 hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ h_step_44832)
  rw [← eq_of_weierstrass_zmod_lem_3 he₁ he₂, ← hcomp, eq_of_weierstrass_zmod_lem_3 he₂ he₂, hR]

end AuxNs3019
