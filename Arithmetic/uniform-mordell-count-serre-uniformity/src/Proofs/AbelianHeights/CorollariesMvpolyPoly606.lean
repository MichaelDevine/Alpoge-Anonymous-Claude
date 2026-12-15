module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module PowerSeries Matrix

noncomputable def mvpolyPolyDef_606 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ k, MvPolynomial.C (b k) * MvPolynomial.X 0 ^ (k.1 : ℕ) * MvPolynomial.X 1 ^ (k.2 : ℕ)

def MvpolyPolyMvpolyStruct10 (p M : ℕ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u →
    IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] B

def IsCoeffAbsMvpolyExistsPred (H : ℝ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m, ∃ z : ℤ, B.coeff m = z ∧ |(z : ℝ)| ≤ H

def PrimeSpectrumLogHeightIdealNormStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : L) (S : Finset (HeightOneSpectrum (𝓞 L))), x ≠ 0 →
    ∑ w ∈ S, (max (valPrimeSpectrumDef_6 w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ Height.logHeight₁ x

def PrimeStruct80 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ : ℤ) (u u' : K), p.Prime →
    IsAbelianHeightsExistsPred16 p j₀ u → IsAbelianHeightsExistsPred16 p j₀ u' → u' = u ∨ u' * u = 1

def IsMatrixPrimeAbsIffPred : Prop :=
  IsPolyCoeffNatDegIffPred → PrimeStruct80 → ∀ p D M : ℕ, p.Prime → abelianHeightsDef_344 ≤ p → D ≤ 10 ^ 9 →
    M ≤ 10 ^ 16 → ∃ A : Matrix (Fin (4 * M)) (Fin (D + 1) × Fin (D + 1)) ℤ,
      (∀ i k, |(A i k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧ ∀ b : Fin (D + 1) × Fin (D + 1) → ℚ,
        (A.map (Int.cast : ℤ → ℚ)) *ᵥ b = 0 ↔ MvpolyPolyMvpolyStruct10 p M (mvpolyPolyDef_606 D b)

def IsMvpolyPolyPrimeExistsPred30 : Prop :=
  IsPolyCoeffNatDegIffPred → PrimeStruct80 → IsMatrixPrimeAbsIffPred → ∀ p : ℕ, p.Prime → abelianHeightsDef_344 ≤ p →
    ∃ B : MvPolynomial (Fin 2) ℚ, B ≠ 0 ∧ (∀ i, B.degreeOf i < 10 ^ 5) ∧
      IsCoeffAbsMvpolyExistsPred ((p : ℝ) ^ 10 ^ 11) B ∧ MvpolyPolyMvpolyStruct10 p (10 ^ 9) B

def MvpolyPolyPrimeSpectrumStruct6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (B : MvPolynomial (Fin 2) ℚ) (H : ℝ) (M : ℕ) (j₀ : ℤ) (φ : L⟦X⟧) (x y : L),
    IsCoeffAbsMvpolyExistsPred H B →
    (X : L⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : L) + X, C (j₀ : L) + φ] B →
    (∀ μ, w.valuation L (coeff μ φ) ≤ 1) → w.valuation L (x - j₀) < 1 →
    (∀ μ, w.valuation L (y - j₀ - (trunc μ φ).eval (x - j₀)) ≤ w.valuation L (x - j₀) ^ μ) →
      w.valuation L (MvPolynomial.aeval ![x, y] B) ≤ w.valuation L (x - j₀) ^ M

def IsSubmoduleMatrixAbsExistsPred2 : Prop :=
  ∀ (R : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix (Fin R) ι ℤ) (H : ℝ), 1 ≤ H →
    (∀ i k, |(A i k : ℝ)| ≤ H) → ∃ s : Finset (ι → ℤ),
      (∀ v ∈ s, A *ᵥ v = 0 ∧ ∀ k, |(v k : ℝ)| ≤ ((R + 1) * H) ^ R) ∧
      ∀ b : ι → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ b = 0 →
        b ∈ Submodule.span ℚ ((fun v : ι → ℤ => fun k => (v k : ℚ)) '' (s : Set (ι → ℤ)))

def IsMvpolyPolyPrimeExistsPred12 : Prop :=
  IsPolyCoeffNatDegIffPred → IsMvpolyPolyPrimeNeZeroPred14 → MvpolyPolyIrredStruct → PrimeStruct80 → IsMatrixPrimeAbsIffPred →
    ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → abelianHeightsDef_344 ≤ p → B ≠ 0 →
      (∀ i, B.degreeOf i < 10 ^ 5) → ∃ b,
        MvpolyPolyMvpolyStruct10 p (3 * 10 ^ 15) (mvpolyPolyDef_606 (2 * 10 ^ 8) b) ∧
          IsRelPrime (mvpolyPolyDef_606 (2 * 10 ^ 8) b) B

def IsMvpolyPolyPrimeExistsPred24 : Prop :=
  IsPolyCoeffNatDegIffPred → IsMvpolyPolyPrimeNeZeroPred14 → MvpolyPolyIrredStruct → PrimeStruct80 → IsMatrixPrimeAbsIffPred → IsSubmoduleMatrixAbsExistsPred2 →
    IsMvpolyPolyPrimeExistsPred12 → ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → abelianHeightsDef_344 ≤ p →
      B ≠ 0 → (∀ i, B.degreeOf i < 10 ^ 5) → ∃ A : MvPolynomial (Fin 2) ℚ,
        (∀ i, A.degreeOf i ≤ 2 * 10 ^ 8) ∧ IsCoeffAbsMvpolyExistsPred ((p : ℝ) ^ 10 ^ 33) A ∧
          MvpolyPolyMvpolyStruct10 p (3 * 10 ^ 15) A ∧ IsRelPrime A B

def AbelianHeightsNs158 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (f : Polynomial ℤ) (x : L), f ≠ 0 →
    Polynomial.aeval x f = 0 → ht x ≤ log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)

def IsMvpolyPolyPrimeExistsPred76 : Prop :=
  ∀ (A B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ), 1 ≤ H → IsRelPrime A B →
    (∀ i, A.degreeOf i ≤ D) → (∀ i, B.degreeOf i ≤ D) → IsCoeffAbsMvpolyExistsPred H A →
    IsCoeffAbsMvpolyExistsPred H B → ∃ f : Polynomial ℤ, f ≠ 0 ∧
      (∑ i ∈ f.support, |(f.coeff i : ℝ)|) ≤ (4 * (D + 1) ^ 2 * H) ^ (2 * D) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x y : K), MvPolynomial.aeval ![x, y] A = 0 →
        MvPolynomial.aeval ![x, y] B = 0 → Polynomial.aeval x f = 0

def PolynomialRingsIntegerNs : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ) (x y : L),
    1 ≤ H → (∀ i, B.degreeOf i ≤ D) → IsCoeffAbsMvpolyExistsPred H B →
      ht (MvPolynomial.aeval ![x, y] B) ≤ Real.log H + 2 * Real.log (D + 1) + D * (ht x + ht y)

def IsAbelianHeightsEqPred986 : Prop :=
  PrimeStruct140 → IsPolyCoeffNatDegIffPred → IsMvpolyPolyPrimeNeZeroPred14 → MvpolyPolyIrredStruct → PrimeSpectrumPrimeValStruct4 →
    PrimeSpectrumLogHeightIdealNormStruct → PrimeStruct80 → IsMatrixPrimeAbsIffPred → IsMvpolyPolyPrimeExistsPred30 → MvpolyPolyPrimeSpectrumStruct6 →
    IsSubmoduleMatrixAbsExistsPred2 → IsMvpolyPolyPrimeExistsPred12 → IsMvpolyPolyPrimeExistsPred24 → AbelianHeightsNs158 → IsMvpolyPolyPrimeExistsPred76 → PolynomialRingsIntegerNs →
      PrimeSpectrumPrimeSumStruct

end Corollaries
