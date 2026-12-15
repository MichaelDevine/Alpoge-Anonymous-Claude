module
public import Proofs.PolynomialRings.AbelianHeightsNs50PolynomialRingsShift

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.AbelianHeightsNs268
open NumberField IsDedekindDomain

def MvpolyPolyPrimeSpectrumStruct2 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (n : ℕ) (u : Fin n → K)
    (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K), IsPrimeSpectrumPropPred20 w u O →
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    (∀ q : L, q ≠ 0 → w.valuation L q < 1 →
      ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K q)⁻¹ ∈ O) →
    ∀ P : MvPolynomial (Fin n) L, P ≠ 0 → ∃ d, P.coeff d ≠ 0 ∧
      (∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d)) ∧
      O.valuation (MvPolynomial.aeval u P) = O.valuation (algebraMap L K (P.coeff d))

def PolyDerivCoeffStruct2 : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring K) (π : F) (θ : K)
    (g : Polynomial F), π ≠ 0 →
    (∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K π)) →
    g.Monic → (∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1) → Polynomial.aeval θ g = 0 →
    O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 →
    ∀ h : Polynomial F, (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      O.valuation (Polynomial.aeval θ h) < 1 →
      ∃ t r : Polynomial F, (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (r.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧
        Polynomial.aeval θ t * Polynomial.aeval θ h = algebraMap F K π * Polynomial.aeval θ r

def PolyDerivCoeffStruct4 : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring K) (θ : K)
    (g : Polynomial F), g.Monic → (∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1) →
    Polynomial.aeval θ g = 0 → O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 →
    (∀ x ∈ O, ∃ h t : Polynomial F, (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h) →
    ∀ x ∈ O, ∃ q : Polynomial F, (∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval x q) < 1 ∧
      O.valuation (Polynomial.aeval x (Polynomial.derivative q)) = 1

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.AbelianHeightsNs268
