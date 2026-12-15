module
public import Proofs.AbelianHeights.AbelianHeightsNs198AbelianHeightsStruct126

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

def IsPrimeSpectrumIdealNormIdealExistsPred20 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical m) + C

def IsDiscrFinrankPrimeExistsPred4 : Prop :=
  ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (t : Fin 4 → F), finrank ℚ F ≤ 24 ∧
      IsWittSubspaceEqZeroPred16 (a : F) x y t ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → (p : ℤ) ∣ 2 * (4 * a ^ 3 + 27 * b ^ 2)

def IsAbelianHeightsEqPred1170 : Prop := AbelianHeightsStruct126 → IsDiscrFinrankPrimeExistsPred4

end Arithmetic2.AbelianHeightsNs198
