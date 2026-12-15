module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

def primeSpectrumDef_68 (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def primeSpectrumDef_10 {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v x then primeSpectrumDef_68 k (valPrimeSpectrumDef_6 v x) (valPrimeSpectrumDef_6 v (x - 1728)) else 0

def WittSubspaceNs442 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (valPrimeSpectrumDef_6 w j) - 144 * valPrimeSpectrumDef_6 w (p : L) + g w ≤ valPrimeSpectrumDef_6 w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def IsPrimeSumExistsPred10 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ valPrimeSpectrumDef_6 w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ valPrimeSpectrumDef_6 w Δ) → 0 ≤ valPrimeSpectrumDef_6 w (y ^ 24 / Δ ^ (2 * k)) →
      (primeSpectrumDef_68 k (valPrimeSpectrumDef_6 w (c₄ ^ 3 / Δ)) (valPrimeSpectrumDef_6 w (c₄ ^ 3 / Δ - 1728)) : ℤ) ≤ valPrimeSpectrumDef_6 w (y ^ 24 / Δ ^ (2 * k))

def CoreArithmeticNs2370 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def AbelianHeightsNs428 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      valPrimeSpectrumDef_6 w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * valPrimeSpectrumDef_6 v x

def PrimeSpectrumIdealNormIdealStruct38 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (primeSpectrumDef_10 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (primeSpectrumDef_10 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def PrimeSpectrumIdealNormIdealStruct26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def PrimeSpectrumIdealNormIdealStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ valPrimeSpectrumDef_6 v (jInv W) → (3 : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ) →
    IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 1 / p * ht (jInv W) + log p →
    (∑ᶠ v, (primeSpectrumDef_10 (6 * p) k (jInv W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (jInv W) + 444 * log p →
      logarithmicRadical (jInv W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv W) + 50 * log p

def AbelianHeightsNs530 : Prop := PrimeSpectrumIdealNormIdealStruct26 → PrimeSpectrumIdealNormIdealStruct4

def AbelianHeightsNs396 : Prop :=
  WittSubspaceNs442 → IsPrimeSumExistsPred10 → CoreArithmeticNs2370 → AbelianHeightsNs428 → PrimeSpectrumIdealNormIdealStruct38 → PrimeSpectrumIdealNormIdealStruct4 →
    IsAbelianHeightsEqPred812

end Arithmetic2.Variants.MatrixLinearNs12
