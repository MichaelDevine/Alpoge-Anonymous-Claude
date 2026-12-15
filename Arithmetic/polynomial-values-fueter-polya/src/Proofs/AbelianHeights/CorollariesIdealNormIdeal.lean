module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def idealNormIdealDiscrDef {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def primeSpectrumDef_66 {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (valPrimeSpectrumDef_6 v j = 1 ∨ valPrimeSpectrumDef_6 v j = 2 ∨ valPrimeSpectrumDef_6 v (j - 1728) = 1)}

def primeSpectrumDef_38 {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -valPrimeSpectrumDef_6 v j ∧ -valPrimeSpectrumDef_6 v j < M}

def AbelianHeightsStruct20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → logarithmicRadical (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + idealNormIdealDiscrDef (primeSpectrumDef_66 n j) +
      idealNormIdealDiscrDef (primeSpectrumDef_38 n M j) + 2 * log 1728

def AbelianHeightsStruct166 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), IsAbelianHeightsNeZeroPred88 F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    idealNormIdealDiscrDef (primeSpectrumDef_66 n j) + idealNormIdealDiscrDef (primeSpectrumDef_38 n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end Corollaries
