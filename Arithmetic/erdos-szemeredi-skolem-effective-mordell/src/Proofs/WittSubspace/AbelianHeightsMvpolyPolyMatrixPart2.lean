module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart39
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdeal
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

def IsMvpolyPolyMatrixExistsPred60 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ N N₁ : ℕ, 0 < N ∧ IsFinrankMatrixExistsPred2 g M hM N₁ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → IsMvpolyPolyPropPred62 hM ρ y N₁ →
        ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ a : L, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 L),
            ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
              Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w

def IsWittSubspaceExistsPred274 : Prop :=
  IsMvpolyPolyMatrixExistsPred60 → IsMvpolyPolyMatrixLtPred8 → IsCoeffExistsPred → IsArtinGaloisMemPred20 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM) →
    IsMvpolyPolyMatrixExistsPred98

def IsWittSubspaceExistsPred88 : Prop :=
  IsMvpolyPolyMatrixExistsPred60 → IsMvpolyPolyMatrixLtPred8 → IsCoeffExistsPred → IsArtinGaloisMemPred20 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM) →
    IsMvpolyPolyMatrixExistsPred30

end Arithmetic2.AbelianHeights
