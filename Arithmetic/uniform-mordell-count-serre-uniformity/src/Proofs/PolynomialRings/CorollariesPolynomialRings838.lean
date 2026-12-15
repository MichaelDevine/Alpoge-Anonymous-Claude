module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

noncomputable def polynomialRingsDef_838 (z : ℂ) : ℂ :=
  1728 * ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 /
    (ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2)

noncomputable def polynomialRingsDef_410 (a b c d : ℤ) (τ : ℂ) : ℂ := (a * τ + b) / (c * τ + d)

noncomputable def coeffDef_24 (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

noncomputable def derivDef_86 (j₀ : ℂ) (ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * deriv ψ s * deriv (deriv (deriv ψ)) s - 3 * deriv (deriv ψ) s ^ 2) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2 * ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)) +
    deriv ψ s ^ 4 * ((j₀ + ψ s) ^ 2 - 1968 * (j₀ + ψ s) + 2654208) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2) -
    deriv ψ s ^ 2 * ((j₀ + s) ^ 2 - 1968 * (j₀ + s) + 2654208) *
      ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)

def IsPolynomialRingsNeZeroPred52 : Prop :=
  ∀ (j₀ : ℤ), j₀ = 0 ∨ j₀ = 1728 → ∀ (u : ℂ) (φ ψ : ℂ⟦X⟧), u ≠ 0 → IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) u φ →
    IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) u ψ → φ = ψ

def IsDerivEventuallyPred : Prop :=
  ∀ (j₀ u : ℂ) (ψ : ℂ → ℂ), AnalyticAt ℂ ψ 0 → ψ 0 = 0 → deriv ψ 0 = u →
    (∀ᶠ s in 𝓝 0, derivDef_86 j₀ ψ s = 0) → IsMvpolyPolyCoeffEqZeroPred2 j₀ u (coeffDef_24 ψ)

def IsMvpolyPolyEventuallyPred8 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (A : MvPolynomial (Fin 2) ℂ), AnalyticAt ℂ ψ 0 →
    MvPolynomial.aeval ![C j₀ + X, C j₀ + coeffDef_24 ψ] A = 0 →
      ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0

def IsMvpolyPolyPrimeEventuallyPred : Prop :=
  ∀ (p : ℕ) (a b c d : ℤ) (A : MvPolynomial (Fin 2) ℂ) (τ₀ : ℂ), p.Prime → a * d - b * c = p →
    A.degreeOf 1 ≤ p → 0 < τ₀.im → (∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![polynomialRingsDef_838 τ, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ)] A = 0) → A = 0

def IsDerivEventuallyPred2 : Prop :=
  ∀ (g R M : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ), 0 < e → IsPrimitiveRoot ζ e → AnalyticAt ℂ g τ₀ →
    g τ₀ = 0 → deriv g τ₀ ≠ 0 → AnalyticAt ℂ R τ₀ → R τ₀ = τ₀ → AnalyticAt ℂ M τ₀ → M τ₀ = τ₀ →
    (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) → (∀ᶠ τ in 𝓝 τ₀, R (M τ) = M (R τ)) →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv M τ₀ ^ e ∧
        ∀ᶠ τ in 𝓝 τ₀, g (M τ) ^ e = ψ (g τ ^ e)

def IsDerivPrimeEventuallyPred : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ), p.Prime → IsAbelianHeightsExistsPred16 p j₀ u →
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ polynomialRingsDef_410 a b c d τ₀ = τ₀ ∧
      deriv (polynomialRingsDef_410 a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (polynomialRingsDef_410 a b c d τ) = polynomialRingsDef_410 a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_838 τ = j₀ + g τ ^ e

def IsPolynomialRingsEventuallyPred6 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im → 0 < a * d - b * c →
    polynomialRingsDef_838 τ₀ = j₀ → AnalyticAt ℂ ψ 0 →
    (∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ) = j₀ + ψ (polynomialRingsDef_838 τ - j₀)) →
    (∀ᶠ τ in 𝓝[≠] τ₀, polynomialRingsDef_838 τ ≠ j₀) → ∀ᶠ s in 𝓝 0, derivDef_86 j₀ ψ s = 0

def IsPolynomialRingsEqPred300 : Prop :=
  IsPolynomialRingsNeZeroPred52 → IsDerivEventuallyPred → IsMvpolyPolyEventuallyPred8 → IsMvpolyPolyPrimeEventuallyPred → IsDerivEventuallyPred2 →
    IsDerivPrimeEventuallyPred → IsPolynomialRingsEventuallyPred6 → IsMvpolyPolyPrimeNeZeroPred14

end Corollaries
