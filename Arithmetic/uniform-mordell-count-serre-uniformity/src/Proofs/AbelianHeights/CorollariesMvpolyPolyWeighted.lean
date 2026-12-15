module
public import Proofs.AbelianHeights.AbelianHeightsNs460AbelianHeights2
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

@[expose] public section

namespace Corollaries

open AbcStatement Arithmetic2.AbelianHeightsNs460 IsDedekindDomain NumberField Real Module Height

def IsMvpolyPolyWeightedHomogExistsPred12 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          C * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + δ)

def AbelianHeightsNs198 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + δ)

def IsAbelianHeightsEqPred586 : Prop := IsMvpolyPolyLogHeightExistsPred14 → IsMvpolyPolyWeightedHomogExistsPred12 ∧ AbelianHeightsNs198

def IsWittSubspaceEqZeroPred16 {K : Type} [CommRing K] (a x y : K) (t : Fin 4 → K) : Prop :=
  t 0 + t 1 + t 2 + t 3 = 0 ∧
  t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3 = -6 * x ∧
  t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3 = 8 * y ∧
  t 0 * t 1 * t 2 * t 3 = -(4 * a + 3 * x ^ 2)

def wittSubspaceDef_922 {K : Type} [CommRing K] (t : Fin 4 → K) (σ : Equiv.Perm (Fin 4)) : K :=
  (t (σ 0) - t (σ 1)) * (t (σ 1) - t (σ 2)) * (t (σ 2) - t (σ 3))

def wittSubspaceDef_378 {K : Type} [CommRing K] (t : Fin 4 → K) : Fin 5 → Fin 2 → K :=
  ![![t 0, 1], ![t 1, 1], ![t 2, 1], ![t 3, 1], ![1, 0]]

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

def IsMvpolyPolyLogHeightExistsPred42 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (wittSubspaceDef_922 t) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 (wittSubspaceDef_378 t) + ε * logHeightSumDef (wittSubspaceDef_378 t) +
          log |(discr F : ℝ)| + C

def IsAbelianHeightsEqPred612 : Prop := IsMvpolyPolyLogHeightExistsPred14 → IsMvpolyPolyLogHeightExistsPred42

def IsMvpolyPolyWeightedHomogExistsPred2 : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), IsWittSubspaceEqZeroPred16 a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def IsPrimeSpectrumIdealNormIdealExistsPred26 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 (a : F) x y t →
      Function.Injective t ∧
      IsPrimeSpectrumIdealNormIdealExistsPred46 (wittSubspaceDef_378 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      logHeightSumDef (wittSubspaceDef_378 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def AbelianHeightsNs482 : Prop := AbelianHeightsStruct126 → IsPrimeSpectrumIdealNormIdealExistsPred26

def IsLogHeightFinrankAbsExistsPred : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsWittSubspaceEqZeroPred16 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (wittSubspaceDef_922 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def IsAbelianHeightsEqPred912 : Prop := IsNormExistsPred18 → PrimeSpectrumStruct18 → AbelianHeightsStruct126 → IsLogHeightFinrankAbsExistsPred

def IsCoreArithmeticEqPred2078 : Prop :=
  IsMvpolyPolyLogHeightExistsPred42 → IsMvpolyPolyWeightedHomogExistsPred2 → IsDiscrFinrankPrimeExistsPred4 → IsPrimeSpectrumIdealNormIdealExistsPred20 → IsPrimeSpectrumIdealNormIdealExistsPred26 → IsLogHeightFinrankAbsExistsPred →
    IsMvpolyPolyWeightedHomogExistsPred12

def IsCoreArithmeticEqPred1400 : Prop := IsMvpolyPolyWeightedHomogExistsPred12 → AbelianHeightsNs198

end Corollaries
