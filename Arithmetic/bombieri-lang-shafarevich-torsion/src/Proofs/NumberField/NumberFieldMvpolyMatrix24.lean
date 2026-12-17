module
public import Proofs.WittVector.WittNumberFieldMvpoly11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Height Module

namespace Cone

variable (𝒞 : Cone)

def aux_sym_1161 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (t a)) y

def AuxNs5247 (g e d : ℕ) (ε : ℝ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) → (∃ α, aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          err (Real.log |(discr L : ℝ)| / finrank ℚ L) (Real.log |(discr L' : ℝ)|)

end Cone

def auxDef_14090 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.auxDef_208 g e b → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ,
    𝒞.AuxNs5247 g e d ε fun D _ => g * D + C

def numberFieldMatrixFinrankDef_10 : Prop :=
  ∀ (𝒞 : Cone) (g M : ℕ), 𝒞.AuxNs431 g M → ∃ D : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    (∃ f, auxDef_8630 M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (aux_sym_7857 : 𝒞.θ ≃ aux_sym_10374 g M) (aux_sym_3847 : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ D ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y') G = 0) ∧
        (∃ α, aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y') (𝒞.W f)) = κ * auxDef_8630 M τ (aux_sym_3847 f)

def numberFieldRingHomAlgHomDef_7 : Prop :=
  ∀ (L L₁ L₂ ι ι' : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁]
    [Field L₂] [NumberField L₂] [Algebra L L₂] [Finite ι] [Finite ι'] (i₁ : L₁ →+* ℂ)
    (i₂ : L₂ →+* ℂ) (e : ι ≃ ι') (w₁ : ι → L₁) (w₂ : ι' → L₂) (κ : ℂ),
    i₁.comp (algebraMap L L₁) = i₂.comp (algebraMap L L₂) → κ ≠ 0 →
    (∀ j, i₁ (w₁ j) = κ * i₂ (w₂ (e j))) → numberFieldFinrankDef_41 L w₁ = numberFieldFinrankDef_41 L w₂

end aux_sym_5167.aux_sym_6953
