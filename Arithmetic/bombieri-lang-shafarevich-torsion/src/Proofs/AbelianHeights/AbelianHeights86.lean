module
public import Proofs.WittSubspace.AbelianHeightsCone

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Height Module

namespace Cone

variable (𝒞 : Cone)

def abelianHeightsDef_86 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (t a)) y

def WittSubspaceNs914 (g e d : ℕ) (ε : ℝ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      (∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) → (∃ α, aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          err (Real.log |(discr L : ℝ)| / finrank ℚ L) (Real.log |(discr L' : ℝ)|)

end Cone

def IsAbelianHeightsExistsPred288 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.IsWeightedHomogPrimeTotDegExistsPred g e b → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ,
    𝒞.WittSubspaceNs914 g e d ε fun D _ => g * D + C

def IsMatrixExistsPred106 : Prop :=
  ∀ (𝒞 : Cone) (g M : ℕ), 𝒞.CoreArithmeticNs218 g M → ∃ D : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    (∃ f, matrixDetMatrixDef_8 M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (val_fld_4770 : 𝒞.θ ≃ CoreArithmeticNs3768 g M) (val_fld_2292 : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ D ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 (y ∘ val_fld_4770) y') G = 0) ∧
        (∃ α, aeval (𝒞.abelianHeightsDef_86 (y ∘ val_fld_4770) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.abelianHeightsDef_86 (y ∘ val_fld_4770) y') (𝒞.W f)) = κ * matrixDetMatrixDef_8 M τ (val_fld_2292 f)

def IsAbelianHeightsNeZeroPred16 : Prop :=
  ∀ (L L₁ L₂ ι ι' : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁]
    [Field L₂] [NumberField L₂] [Algebra L L₂] [Finite ι] [Finite ι'] (i₁ : L₁ →+* ℂ)
    (i₂ : L₂ →+* ℂ) (e : ι ≃ ι') (w₁ : ι → L₁) (w₂ : ι' → L₂) (κ : ℂ),
    i₁.comp (algebraMap L L₁) = i₂.comp (algebraMap L L₂) → κ ≠ 0 →
    (∀ j, i₁ (w₁ j) = κ * i₂ (w₂ (e j))) → abelianHeightsDef_280 L w₁ = abelianHeightsDef_280 L w₂

end Arithmetic2.AbelianHeights
