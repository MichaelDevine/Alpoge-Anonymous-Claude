module
public import Proofs.Measure.MeasureIntegralIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField

variable {g M : ℕ}

def complexExpDef_8 (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def auxDef_13416 (hM : 0 < M) (k : ℕ) (c : aux_sym_10374 g M) : aux_sym_10374 g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def complexExpSumDef_5 (M k : ℕ) (c : aux_sym_10374 g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def numberFieldMvpolyMatrixDef_27 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = complexExpDef_8 M 1 → s ζ = complexExpDef_8 M k) →
          ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), AuxNs1421 τ' ∧
            RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ (complexExpSumDef_5 M k) ∧
            (fun c => complexExpSumDef_5 M k c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y)

def numberFieldMvpolyMatrixDef_42 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
        ∃ m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = complexExpDef_8 M 1 → s ζ = complexExpDef_8 M k) →
            ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), AuxNs1421 τ' →
              RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ (complexExpSumDef_5 M k) →
              (fun c => complexExpSumDef_5 M k c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, mvpolyMatrixDetDef_8 hM m₀ s τ' σ (complexExpSumDef_5 M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def numberFieldMvpolyMatrixDef_11 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L) (κ : ℂ),
      matrixComplexDef_138 M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          (∀ᵐ z, mvpolyMatrixDetDef_8 hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          numberFieldKaehlerMvpolyDef hM ρ y m₀ N₁

def auxDef_10845 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    numberFieldMvpolyMatrixDef_27 g M hM ∧ numberFieldMvpolyMatrixDef_42 g M hM ∧ numberFieldMvpolyMatrixDef_11 g M hM N₁

def auxDef_11304 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    numberFieldMvpolyMatrixDef_28 g M hM N₁

def ringHomCoprimeComplexDef : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = complexExpDef_8 M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = complexExpDef_8 M 1 → s ζ = complexExpDef_8 M k

def coprimeDef_21 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, ∀ c, σ c = auxDef_13416 hM k c

def normDef_21 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : aux_sym_10374 g M, ‖complexExpSumDef_5 M k c‖ = 1) ∧
      (∀ c : aux_sym_10374 g M, auxDef_13416 hM 1 c = c) ∧
      (∀ c : aux_sym_10374 g M, complexExpSumDef_5 M 1 c = 1)

def matrixRingHomComplexDef_14 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    mvpolyMatrixIdealDef_7 L i τ M (Equiv.refl _) (fun _ => 1) = mvpolyMatrixIdealDef_10 L i τ M

def auxDef_4779 : Prop :=
  ringHomCoprimeComplexDef → coprimeDef_21 → normDef_21 → matrixRingHomComplexDef_14 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), numberFieldMvpolyMatrixDef_27 g M hM → numberFieldMvpolyMatrixDef_42 g M hM →
      numberFieldMvpolyMatrixDef_11 g M hM N₁ → numberFieldMvpolyMatrixDef_28 g M hM N₁

def numberFieldRingHomComplexDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def mvpolyMatrixRingHomDef (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), AuxNs1421 τ' ∧
        (fun c => complexExpSumDef_5 M k c * matrixComplexDef_138 M τ' (σ c)) = κ • (φ ∘ matrixComplexDef_138 M τ) ∧
        ∀ P : MvPolynomial (aux_sym_10374 g M) ℂ,
          (∀ z, eval (fun c => aux_sym_3667 M τ z c) P = 0) ↔
            ∀ z, eval (fun c => complexExpSumDef_5 M k c * aux_sym_3667 M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def auxDef_5070 : Prop :=
  ringHomCoprimeComplexDef → numberFieldRingHomComplexDef →
    ∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef g M hM → numberFieldMvpolyMatrixDef_27 g M hM

end aux_sym_5167.aux_sym_6953
