module
public import Proofs.AbelianHeights.AbelianHeightsNs152DiscrFinrankAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain Real Module AbcStatement Height

def PrimeSpectrumFinPlaceStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(valPrimeSpectrumDef_6 v x : ℝ)) * logNorm v

def PrimeSpectrumLogHeightSumStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(valPrimeSpectrumDef_6 v x : ℝ)) * logNorm v) ≤ logHeight₁ x

def PrimeSpectrumStruct24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    valPrimeSpectrumDef_6 v x⁻¹ = -valPrimeSpectrumDef_6 v x

def PrimeSpectrumLogHeightSumStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (valPrimeSpectrumDef_6 v x : ℝ) * logNorm v) ≤ logHeight₁ x

def LogHeightFinrankStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def LogHeightFinrankStruct16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def PrimeSpectrumAbsStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v x ≠ 0}.Finite

def PrimeSpectrumFinrankSumStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      logarithmicRadical x ≤ primeSpectrumFinrankSumDef_4 a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (valPrimeSpectrumDef_6 v x : ℝ) * logNorm v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (valPrimeSpectrumDef_6 v (x - 1) : ℝ) * logNorm v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(valPrimeSpectrumDef_6 v x : ℝ)) * logNorm v)) / finrank ℚ F

def IsAbelianHeightsEqPred1176 : Prop :=
  PrimeSpectrumLogHeightSumStruct2 → PrimeSpectrumLogHeightSumStruct4 → LogHeightFinrankStruct16 → PrimeSpectrumFinrankSumStruct → IsCoreArithmeticExistsPred98 → IsDiscrFinrankAbsExistsPred12

def IsAbelianHeightsEqPred602 : Prop :=
  PrimeSpectrumLogHeightSumStruct2 → PrimeSpectrumLogHeightSumStruct4 → LogHeightFinrankStruct16 → PrimeSpectrumFinrankSumStruct → Uniform2 → IsDiscrFinrankAbsExistsPred10

end Arithmetic2.AbelianHeightsNs152
