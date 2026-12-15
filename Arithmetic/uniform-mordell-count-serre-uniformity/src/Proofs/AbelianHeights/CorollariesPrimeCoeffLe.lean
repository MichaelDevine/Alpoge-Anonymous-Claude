module
public import Proofs.AbelianHeights.CorollariesAbelianHeights486
public import Proofs.PolynomialRings.CorollariesPolynomialRings838
public import Proofs.AbelianHeights.CorollariesMatrixZmodZmod

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def IsPrimeCoeffLePred4 : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (abelianHeightsDef_486 ℂ j₀).toAffine.Point)
    (x₁ h_step_hyp_49506 : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) → IsAbelianHeightsPropPred16 p j₀ T φ →
      IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) (coeff 1 φ) φ

def AbelianHeightsStruct92 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def IsAbelianHeightsEqPred266 : Prop :=
  AbelianHeightsStruct92 → IsPrimeCoeffLePred4 → PrimeStruct160

def IsPrimeExistsPred24 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (abelianHeightsDef_486 ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 f)

def IsPrimeExistsPred144 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (abelianHeightsDef_486 ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (abelianHeightsDef_358 j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 F) = abelianHeightsDef_226 (abelianHeightsDef_486 ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) =
          jInv (abelianHeightsDef_486 ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, jInv (abelianHeightsDef_358 j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = abelianHeightsDef_226 (abelianHeightsDef_358 j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def IsPrimeEventuallyPred6 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (abelianHeightsDef_358 j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = abelianHeightsDef_506 j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ polynomialRingsDef_838 τ₀ = j₀ ∧ polynomialRingsDef_410 a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), polynomialRingsDef_838 (τ t) = jInv (abelianHeightsDef_358 j₀ t) ∧
          polynomialRingsDef_838 (polynomialRingsDef_410 a b c d (τ t)) = abelianHeightsDef_226 (abelianHeightsDef_358 j₀ t) p (S t)

def IsAbelianHeightsEventuallyPred4 : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    polynomialRingsDef_838 τ₀ = j₀ → 0 < a * d - b * c → polynomialRingsDef_410 a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ) = j₀ + ψ (polynomialRingsDef_838 τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, polynomialRingsDef_838 τ ≠ j₀

def IsPolyEventuallyPred : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, coeffDef_24 F - C j₀ -
        Polynomial.aeval (coeffDef_24 G - C j₀) (trunc μ φ) = (coeffDef_24 G - C j₀) ^ μ * g) →
      φ = coeffDef_24 ψ

def IsAbelianHeightsEqPred754 : Prop :=
  IsPrimeExistsPred24 → IsPrimeExistsPred144 → IsPrimeEventuallyPred6 → IsAbelianHeightsEventuallyPred4 →
    IsPolyEventuallyPred → IsPolynomialRingsEventuallyPred6 → IsDerivEventuallyPred →
      IsPrimeCoeffLePred4

def IsContEventuallyPred4 : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def IsAbelianHeightsEqPred952 : Prop :=
  IsSurjIffPred2 → IsAbelianHeightsNeZeroPred12 → IsPrimeProdZmodNeZeroPred → IsContEventuallyPred4 →
    IsPrimeEventuallyPred6

end Corollaries

