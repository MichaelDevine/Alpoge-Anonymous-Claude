module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeighted

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

def IsNormExistsPred22 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖wittSubspaceDef_922 t σ‖

def IsAbelianHeightsEqPred900 : Prop := AbelianHeightsStruct126 → IsNormExistsPred22

def LogHeightFinrankAbsStruct (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (wittSubspaceDef_922 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def IsAbelianHeightsEqPred606 : Prop := IsNormExistsPred22 → PrimeSpectrumStruct18 → AbelianHeightsStruct126 → LogHeightFinrankAbsStruct 9

def PrimeSpectrumIdealNormIdealStruct14 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 (a : F) x y t →
      Function.Injective t ∧
      IsPrimeSpectrumIdealNormIdealExistsPred46 (wittSubspaceDef_378 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      logHeightSumDef (wittSubspaceDef_378 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def IsAbelianHeightsEqPred680 : Prop := AbelianHeightsStruct126 → PrimeSpectrumIdealNormIdealStruct14 50400

def IsPrimeSpectrumIdealNormIdealNeZeroPred6 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities
