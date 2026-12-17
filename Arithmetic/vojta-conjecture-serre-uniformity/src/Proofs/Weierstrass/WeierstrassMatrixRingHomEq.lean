module
public import Proofs.Weierstrass.WeierstrassMatrixRingHomIff
public import Proofs.Matrix.MatrixZmodPrimeIff
public import Proofs.Topology.ComplexTendstoNhdsEqZero

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem eq_of_ring_hom_zmod_lem_4 (hF : weierstrassComplexDef_18) (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) (hp : 3 ≤ p) (he₁ : weierstrassZmodComplexDef_5 W₁ p e₁)
    (he₂ : weierstrassZmodComplexDef_5 W₂ p e₂) {ω : ℂ} (h_step_2733 : ω ∈ aux_decl_480 L₁ L₁)
    {h_step_12225 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_step_52931 : ∀ z, h_step_12225 (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₁ L₁ (ω * z))
    (hV : ∀ β ∈ aux_decl_480 L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, weierstrassMatrixZmodDef e₁ e₂ Ψ = a • 1 + b • weierstrassMatrixZmodDef e₁ e₁ h_step_12225)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, auxDef_8265 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      auxDef_8265 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (h_step_53155 : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ aux_decl_480 L₁ L₂) (h_step_31154 : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ aux_decl_480 L₁ L₂, τ β = u * β) : ∀ β ∈ aux_decl_480 L₁ L₂, τ β = β := by
  classical
  set R := weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) hτ₁)
  set N := weierstrassMatrixZmodDef e₁ e₁ h_step_12225
  have h_step_14946 : Commute R N := by
    have h := ring_hom_complex_lem_6 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) h_step_2733 h_step_52931
      (h_step_17131 := h_step_12225) (by simpa [h_step_53155] using h_step_52931)
    exact h.symm
  have h_step_16104 : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply aux_injective_lem_246 (τ : ℂ →+* ℂ) hτ₁
    rw [← matrix_eq_of_zmod_lem_4 he₁, ← matrix_eq_of_zmod_lem_4 he₁, hab]
  have key : ∀ β ∈ aux_decl_480 L₁ L₂, (τ β - β) / p ∈ aux_decl_480 L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := eq_of_weierstrass_complex_lem_12 hF hL₁ hL₂ hβ'
    obtain ⟨h_step_17131, h_step_44832⟩ := eq_of_weierstrass_complex_lem_12 hF hL₁ hL₂
      (mem_of_ring_hom_complex_lem_27 (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := ring_hom_complex_lem_6 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ h_step_44832
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (weierstrassMatrixZmodDef e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (h_step_14946.smul_right b)
    have hM : weierstrassMatrixZmodDef e₁ e₂ h_step_17131 = weierstrassMatrixZmodDef e₁ e₂ Ψ :=
      h_step_16104.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (h_step_17131 - Ψ) (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, h_step_44832, sub_mul]
      exact (map_sub (complexDef_458 hF hL₂) _ _).symm
    refine (iff_of_complex_lem_52 hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← matrix_eq_of_zmod_lem_4 he₂, ← matrix_eq_of_zmod_lem_4 he₂, hM,
      sub_self]
  have hu1 : u = 1 := eq_of_complex_lem_604 hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ h_step_31154
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end AuxNs3019
