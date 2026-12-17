module
public import Proofs.Weierstrass.WeierstrassMatrixRingHomIff
public import Proofs.Matrix.MatrixZmodPrimeIff

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem ring_hom_zmod_eq_lem (hF : weierstrassComplexDef_18) (hL₁ : weierstrassComplexDef_10 W₁ L₁)
    (hL₂ : weierstrassComplexDef_10 W₂ L₂) (he₁ : weierstrassZmodComplexDef_5 W₁ p e₁)
    (he₂ : weierstrassZmodComplexDef_5 W₂ p e₂) {ω : ℂ} (h_step_2733 : ω ∈ aux_decl_480 L₁ L₁)
    {h_step_12225 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_step_52931 : ∀ z, h_step_12225 (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, weierstrassMatrixZmodDef e₁ e₁ h_step_12225 ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ aux_decl_480 L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (h_step_48360 : ∀ z, Ψ₁ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, weierstrassMatrixZmodDef e₁ e₂ Ψ₁ ≠ a • 1 + b • weierstrassMatrixZmodDef e₁ e₁ h_step_12225)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, auxDef_8265 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      auxDef_8265 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (h_step_53155 : τ ω = ω) (h_step_7317 : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, auxDef_8265 (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have h_step_49037 : ∀ z, h_step_12225 (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₁ L₁ (τ ω * z) := by
    simpa only [h_step_53155] using h_step_52931
  have h_step_16323 : ∀ z, Ψ₁ (aux_sym_8733 W₁ L₁ z) = aux_sym_8733 W₂ L₂ (τ β₁ * z) := by
    simpa only [h_step_7317] using h_step_48360
  have h_step_14946 := ring_hom_complex_lem_6 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) h_step_2733 h_step_52931 h_step_49037
  have h_step_20630 := ring_hom_complex_lem_6 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ h_step_48360 h_step_16323
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_lem_8 hN h_step_14946.symm h_step_20630.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← matrix_eq_of_zmod_lem_4 he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end AuxNs3019
