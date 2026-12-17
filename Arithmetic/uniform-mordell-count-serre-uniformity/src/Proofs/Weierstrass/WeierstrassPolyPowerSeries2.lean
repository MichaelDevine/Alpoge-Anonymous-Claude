module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries
public import Proofs.MvPolynomial.MvpolyPowerSeriesPrime
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix40

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def powerSeriesLaurentPrimeDef_8 : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (weierstrassLaurentDef ℂ j₀).toAffine.Point)
    (x₁ h_step_43829 : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) → polyPowerSeriesLaurentDef_2 p j₀ T φ →
      auxDef_9398 (j₀ : ℂ) (coeff 1 φ) φ

def ringHomComplexDef_16 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def auxDef_3345 : Prop :=
  ringHomComplexDef_16 → powerSeriesLaurentPrimeDef_8 → powerSeriesLaurentPrimeDef_9

def powerSeriesLaurentPrimeDef_2 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (weierstrassLaurentDef ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 f)

def laurentPrimeComplexDef : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (weierstrassLaurentDef ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (aux_sym_4300 j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 F) = weierstrassFinsetSumDef_2 (weierstrassLaurentDef ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) =
          aux_sym_4971 (weierstrassLaurentDef ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, aux_sym_4971 (aux_sym_4300 j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def primeComplexAnalyticDef_2 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (aux_sym_4300 j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = aux_sym_6330 j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ aux_sym_7319 τ₀ = j₀ ∧ aux_sym_3585 a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), aux_sym_7319 (τ t) = aux_sym_4971 (aux_sym_4300 j₀ t) ∧
          aux_sym_7319 (aux_sym_3585 a b c d (τ t)) = weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ t) p (S t)

def complexAnalyticEventuallyDef_21 : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    aux_sym_7319 τ₀ = j₀ → 0 < a * d - b * c → aux_sym_3585 a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, aux_sym_7319 (aux_sym_3585 a b c d τ) = j₀ + ψ (aux_sym_7319 τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, aux_sym_7319 τ ≠ j₀

def polyPowerSeriesComplexDef : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, aux_sym_2409 F - C j₀ -
        Polynomial.aeval (aux_sym_2409 G - C j₀) (trunc μ φ) = (aux_sym_2409 G - C j₀) ^ μ * g) →
      φ = aux_sym_2409 ψ

def auxDef_8980 : Prop :=
  powerSeriesLaurentPrimeDef_2 → laurentPrimeComplexDef → primeComplexAnalyticDef_2 → complexAnalyticEventuallyDef_21 →
    polyPowerSeriesComplexDef → complexAnalyticEventuallyDef_10 → complexAnalyticDerivDef_3 →
      powerSeriesLaurentPrimeDef_8

def weierstrassComplexEventuallyDef : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def auxDef_11582 : Prop :=
  weierstrassComplexDef_6 → complexDef_97 → weierstrassZmodPrimeDef_3 → weierstrassComplexEventuallyDef →
    primeComplexAnalyticDef_2

end AuxNs3019

