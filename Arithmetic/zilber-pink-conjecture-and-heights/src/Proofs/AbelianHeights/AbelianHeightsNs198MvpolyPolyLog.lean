module
public import Proofs.AbelianHeights.AbelianHeightsNs198AbelianHeightsStruct126

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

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

end Arithmetic2.AbelianHeightsNs198
