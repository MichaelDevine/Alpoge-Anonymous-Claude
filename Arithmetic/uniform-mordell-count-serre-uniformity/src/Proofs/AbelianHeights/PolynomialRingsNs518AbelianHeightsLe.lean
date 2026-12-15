module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344
public import Proofs.AbelianHeights.PolynomialRingsNs518MvpolyPolyLog
public import Proofs.AbelianHeights.PolynomialRingsNs518LogHeightFinrank
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightExists
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsExists
public import Proofs.PolynomialRings.PolynomialRingsNs518CoreArithmeticNs48

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsAbelianHeightsLePred78 {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : AbelianHeightsNs180 F δ) : Prop :=
  f.CoreArithmeticNs2054 ∧ ∀ g M, f.ArtinGaloisNs4 g M → g.CoreArithmeticNs2054 → f.size ≤ g.size

def IsMvpolyPolyLogHeightExistsPred18 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogMvpolyPolyNeZeroPred G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + ε * logHeightSumDef x + C * (1 + log |(discr F : ℝ)|)

def IsAbelianHeightsEqPred298 : Prop := AbcStatement.IsAbelianHeightsExistsPred142 → IsMvpolyPolyLogHeightExistsPred18

def IsFinrankExistsPred166 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ),
    IsAbelianHeightsLePred78 f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) →
      (∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightSumDef (choice f u s)

def IsAbelianHeightsExistsPred72 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 B

def AbelianHeightsStruct162 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : AbelianHeightsNs180 F δ, IsAbelianHeightsLePred78 f → f.IsNcardAbsLePred4 B) → IsAbelianHeightsExistsPred72 F

def IsAbelianHeightsEqPred1040 : Prop :=
  PolynomialRingsStruct266 → PolynomialRingsStruct434 → PolynomialRingsStruct310 → NcardAbsStruct20 → IsMvpolyPolyLogHeightExistsPred18 → IsLogHeightFinrankExistsPred →
    AbelianHeightsStruct162 → IsLogHeightExistsPred8 → IsPolynomialRingsExistsPred426 → IsFinrankExistsPred166 → ArtinGaloisNs1996 → IsLogHeightFinrankNcardExistsPred →
      ∀ (F : Type) [Field F] [NumberField F], IsAbelianHeightsExistsPred72 F

def IsAbelianHeightsEqPred1088 : Prop := IsFinrankExistsPred166 → CoreArithmeticNs48

end Arithmetic2.PolynomialRingsNs518
