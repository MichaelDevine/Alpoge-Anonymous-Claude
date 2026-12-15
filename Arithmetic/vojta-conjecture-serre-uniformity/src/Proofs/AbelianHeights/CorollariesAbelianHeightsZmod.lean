module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticIff
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart24

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem abelian_heights_prop_of_zmod_lem_6 (hF : IsAbelianHeightsExistsPred152) (hL₁ : IsAbelianHeightsEqPred336 W₁ L₁)
    (hL₂ : IsAbelianHeightsEqPred336 W₂ L₂) (hp : 3 ≤ p) (he₁ : IsZmodPropPred20 W₁ p e₁)
    (he₂ : IsZmodPropPred20 W₂ p e₂) {ω : ℂ} (h_mem_hyp_254 : ω ∈ convexMeasureDef_76 L₁ L₁)
    {h_step_hyp_13862 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_step_hyp_59832 : ∀ z, h_step_hyp_13862 (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₁ L₁ (ω * z))
    (hV : ∀ β ∈ convexMeasureDef_76 L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, matrixZmodZmodDef_6 e₁ e₂ Ψ = a • 1 + b • matrixZmodZmodDef_6 e₁ e₁ h_step_hyp_13862)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (h_step_hyp_60050 : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ convexMeasureDef_76 L₁ L₂) (h_ne_zero_hyp_1132 : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = u * β) : ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = β := by
  classical
  set R := matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) hτ₁)
  set N := matrixZmodZmodDef_6 e₁ e₁ h_step_hyp_13862
  have h_mem_hyp_1210 : Commute R N := by
    have h := abelian_heights_prop_lem_354 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) h_mem_hyp_254 h_step_hyp_59832
      (h_step_hyp_19362 := h_step_hyp_13862) (by simpa [h_step_hyp_60050] using h_step_hyp_59832)
    exact h.symm
  have h_step_hyp_18228 : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply inj_eq_lem_336 (τ : ℂ →+* ℂ) hτ₁
    rw [← abelian_heights_eq_of_zmod_lem_10 he₁, ← abelian_heights_eq_of_zmod_lem_10 he₁, hab]
  have key : ∀ β ∈ convexMeasureDef_76 L₁ L₂, (τ β - β) / p ∈ convexMeasureDef_76 L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := abelian_heights_eq_lem_2616 hF hL₁ hL₂ hβ'
    obtain ⟨h_step_hyp_19362, h_le_hyp_12496⟩ := abelian_heights_eq_lem_2616 hF hL₁ hL₂
      (abelian_heights_mem_lem_140 (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := abelian_heights_prop_lem_354 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ h_le_hyp_12496
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (matrixZmodZmodDef_6 e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (h_mem_hyp_1210.smul_right b)
    have hM : matrixZmodZmodDef_6 e₁ e₂ h_step_hyp_19362 = matrixZmodZmodDef_6 e₁ e₂ Ψ :=
      h_step_hyp_18228.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (h_step_hyp_19362 - Ψ) (matrixMatrixDef_236 W₁ L₁ z) = matrixMatrixDef_236 W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, h_le_hyp_12496, sub_mul]
      exact (map_sub (abelianHeightsDef_606 hF hL₂) _ _).symm
    refine (abelian_heights_iff_lem_84 hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← abelian_heights_eq_of_zmod_lem_10 he₂, ← abelian_heights_eq_of_zmod_lem_10 he₂, hM,
      sub_self]
  have hu1 : u = 1 := core_arithmetic_eq_lem_14612 hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ h_ne_zero_hyp_1132
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end Corollaries
