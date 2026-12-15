module
public import Proofs.WittSubspace.AbelianHeightsNs198PrimeSpectrum6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

def AbelianHeightsStruct126 : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    IsWittSubspaceEqZeroPred16 a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def IsNormExistsPred18 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖wittSubspaceDef_922 t σ‖

def IsAbelianHeightsEqPred1034 : Prop := AbelianHeightsStruct126 → IsNormExistsPred18

def PrimeSpectrumStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      valPrimeSpectrumDef_6 v (wittSubspaceDef_922 t σ) + valPrimeSpectrumDef_6 v ((naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        valPrimeSpectrumDef_6 v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * valPrimeSpectrumDef_6 v (6 : F)

def IsAbelianHeightsEqPred1130 : Prop := AbelianHeightsStruct126 → PrimeSpectrumStruct18

def IsLogHeightFinrankAbsExistsPred : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (wittSubspaceDef_922 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def IsAbelianHeightsEqPred912 : Prop := IsNormExistsPred18 → PrimeSpectrumStruct18 → AbelianHeightsStruct126 → IsLogHeightFinrankAbsExistsPred

end Arithmetic2.AbelianHeightsNs198
