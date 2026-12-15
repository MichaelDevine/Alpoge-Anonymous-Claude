module
public import Proofs.AbelianHeights.MatrixAbsMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField

variable {g M : ℕ}

def IsPolynomialRingsLtPred52 (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def polynomialRingsDef_1190 (hM : 0 < M) (k : ℕ) (c : CoreArithmeticNs3768 g M) : CoreArithmeticNs3768 g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def IsSumLtPred22 (M k : ℕ) (c : CoreArithmeticNs3768 g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def IsMvpolyPolyMatrixExistsPred74 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = IsPolynomialRingsLtPred52 M 1 → s ζ = IsPolynomialRingsLtPred52 M k) →
          ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' ∧
            RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ (IsSumLtPred22 M k) ∧
            (fun c => IsSumLtPred22 M k c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y)

def IsMvpolyPolyMatrixExistsPred110 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
        ∃ m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = IsPolynomialRingsLtPred52 M 1 → s ζ = IsPolynomialRingsLtPred52 M k) →
            ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' →
              RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ (IsSumLtPred22 M k) →
              (fun c => IsSumLtPred22 M k c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, mvpolyPolyDef_400 hM m₀ s τ' σ (IsSumLtPred22 M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def IsMvpolyPolyMatrixExistsPred22 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L) (κ : ℂ),
      matrixDef_668 M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          (∀ᵐ z, mvpolyPolyDef_400 hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          IsMvpolyPolyPropPred224 hM ρ y m₀ N₁

def IsPolynomialRingsExistsPred394 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    IsMvpolyPolyMatrixExistsPred74 g M hM ∧ IsMvpolyPolyMatrixExistsPred110 g M hM ∧ IsMvpolyPolyMatrixExistsPred22 g M hM N₁

def IsPolynomialRingsExistsPred408 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    IsFinrankMatrixExistsPred2 g M hM N₁

def IsCoprimeExistsPred22 : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = IsPolynomialRingsLtPred52 M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = IsPolynomialRingsLtPred52 M 1 → s ζ = IsPolynomialRingsLtPred52 M k

def IsCoprimeExistsPred28 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, ∀ c, σ c = polynomialRingsDef_1190 hM k c

def IsNormLtPred2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : CoreArithmeticNs3768 g M, ‖IsSumLtPred22 M k c‖ = 1) ∧
      (∀ c : CoreArithmeticNs3768 g M, polynomialRingsDef_1190 hM 1 c = c) ∧
      (∀ c : CoreArithmeticNs3768 g M, IsSumLtPred22 M 1 c = 1)

def IsMatrixEqPred62 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    mvpolyPolyIdealDef_146 L i τ M (Equiv.refl _) (fun _ => 1) = mvpolyPolyIdealDef_176 L i τ M

def IsPolynomialRingsLtPred58 : Prop :=
  IsCoprimeExistsPred22 → IsCoprimeExistsPred28 → IsNormLtPred2 → IsMatrixEqPred62 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), IsMvpolyPolyMatrixExistsPred74 g M hM → IsMvpolyPolyMatrixExistsPred110 g M hM →
      IsMvpolyPolyMatrixExistsPred22 g M hM N₁ → IsFinrankMatrixExistsPred2 g M hM N₁

def PolynomialRingsStruct22 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def IsMvpolyPolyMatrixExistsPred6 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' ∧
        (fun c => IsSumLtPred22 M k c * matrixDef_668 M τ' (σ c)) = κ • (φ ∘ matrixDef_668 M τ) ∧
        ∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
          (∀ z, eval (fun c => matrixDef_362 M τ z c) P = 0) ↔
            ∀ z, eval (fun c => IsSumLtPred22 M k c * matrixDef_362 M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def IsPolynomialRingsLtPred62 : Prop :=
  IsCoprimeExistsPred22 → PolynomialRingsStruct22 →
    ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixExistsPred6 g M hM → IsMvpolyPolyMatrixExistsPred74 g M hM

end Arithmetic2.AbelianHeights
