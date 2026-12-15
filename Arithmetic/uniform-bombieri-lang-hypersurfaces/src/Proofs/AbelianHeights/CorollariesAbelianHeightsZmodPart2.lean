module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem abelian_heights_prop_of_zmod_lem (hF : IsAbelianHeightsExistsPred152) (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) (he₁ : IsZmodPropPred20 W₁ p e₁)
    (he₂ : IsZmodPropPred20 W₂ p e₂) {ω : ℂ} (h_mem_hyp_254 : ω ∈ convexMeasureDef_76 L₁ L₁)
    {h_step_hyp_13862 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_step_hyp_59832 : ∀ z, h_step_hyp_13862 (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, matrixZmodZmodDef_6 e₁ e₁ h_step_hyp_13862 ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ convexMeasureDef_76 L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (h_eq_hyp_8462 : ∀ z, Ψ₁ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, matrixZmodZmodDef_6 e₁ e₂ Ψ₁ ≠ a • 1 + b • matrixZmodZmodDef_6 e₁ e₁ h_step_hyp_13862)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (h_step_hyp_60050 : τ ω = ω) (h_step_hyp_8328 : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have h_step_hyp_55380 : ∀ z, h_step_hyp_13862 (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₁ L₁ (τ ω * z) := by
    simpa only [h_step_hyp_60050] using h_step_hyp_59832
  have h_step_hyp_18470 : ∀ z, Ψ₁ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (τ β₁ * z) := by
    simpa only [h_step_hyp_8328] using h_eq_hyp_8462
  have h_mem_hyp_1210 := abelian_heights_prop_lem_354 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) h_mem_hyp_254 h_step_hyp_59832 h_step_hyp_55380
  have h_le_hyp_5738 := abelian_heights_prop_lem_354 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ h_eq_hyp_8462 h_step_hyp_18470
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_lem_16 hN h_mem_hyp_1210.symm h_le_hyp_5738.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← abelian_heights_eq_of_zmod_lem_10 he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end Corollaries
