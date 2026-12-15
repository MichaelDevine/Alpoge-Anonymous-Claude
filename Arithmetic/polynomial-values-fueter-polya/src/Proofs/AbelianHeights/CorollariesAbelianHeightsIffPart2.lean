module
public import Proofs.AbelianHeights.CorollariesSumZmodEq
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEq

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem abelian_heights_iff_lem_84 (hF : IsAbelianHeightsExistsPred152) (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) (he₁ : IsZmodPropPred20 W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ convexMeasureDef_76 L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have supp_deg_mem_lem : ∀ z, p • matrixMatrixDef_236 W₁ L₁ z = matrixMatrixDef_236 W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (abelianHeightsDef_606 hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • matrixMatrixDef_236 W₁ L₁ (ω / p) = 0 := by
      rw [supp_deg_mem_lem, mul_div_cancel₀ _ hp0]
      exact (abelian_heights_iff_lem_158 hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, abelian_heights_iff_lem_158 hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := surj_prop_lem_78 hF hL₁ (e₁ a)
    rw [← hz, supp_deg_mem_lem, abelian_heights_iff_lem_158 hF hL₁] at hT
    rw [← hz, hΨ, abelian_heights_iff_lem_158 hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem abelian_heights_prop_lem_354 (hF : IsAbelianHeightsExistsPred152) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁) (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂)
    (he₁ : IsZmodPropPred20 W₁ p e₁) (he₂ : IsZmodPropPred20 W₂ p e₂)
    (hcong : ∀ a b, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ convexMeasureDef_76 L₁ L₂)
    {Ψ h_step_hyp_19362 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (β * z))
    (h_le_hyp_12496 : ∀ z, h_step_hyp_19362 (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (τ β * z)) :
    matrixZmodZmodDef_6 e₁ e₂ h_step_hyp_19362 * matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁) =
      matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁) * matrixZmodZmodDef_6 e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : matrixZmodZmodDef_6 e₂ e₂ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂) =
      matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (abelian_heights_eq_of_zmod_lem_10 (e₁ := e₁) he₁
      (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := abelian_heights_eq_of_zmod_lem_10 (e₁ := e₂) he₂ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂).comp Ψ = h_step_hyp_19362.comp (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (abelian_heights_prop_lem_600 hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ h_le_hyp_12496)
  rw [← abelian_heights_eq_of_zmod_lem_8 he₁ he₂, ← hcomp, abelian_heights_eq_of_zmod_lem_8 he₂ he₂, hR]

end Corollaries
