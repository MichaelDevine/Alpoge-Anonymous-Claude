module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeightsLe
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightExists
public import Proofs.AbelianHeights.PolynomialRingsNs518MvpolyPolyLog
public import Proofs.AbelianHeights.PolynomialRingsNs518LogHeightFinrank
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsExists
public import Proofs.PolynomialRings.PolynomialRingsNs518CoreArithmeticNs48

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsArtinGaloisLePred84 (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), IsAbelianHeightsNeZeroPred70 x → (∀ i, f.IsAbelianHeightsExistsPred148 (x i)) →
      IsPrimeSpectrumIdealNormIdealExistsPred46 x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def IsLogHeightLePred (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ) (x : Fin 2 → F),
    f.IsAbelianHeightsExistsPred148 x → logHeight x ≤ (C δ : ℝ) * f.size

def LogHeightDiscrFinrankStruct4 (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def IsLogHeightFinrankNcardLePred (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def IsLogHeightFinrankLePred14 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), IsAbelianHeightsNeZeroPred70 x →
    logHeightSumDef x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (prodDef_50 x) - IsPrimeSpectrumIdealNormIdealExistsPred46 x) +
      10 * k ^ 2 * IsPrimeSpectrumIdealNormIdealExistsPred46 x + (C k : ℝ) * finrank ℚ F

def ArtinGaloisBoundsNs4 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ),
    f.PolynomialRingsNs74 → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) → (∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ logHeightSumDef (choice f u s)

def IsFinrankExistsPred176 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ),
    IsAbelianHeightsLePred78 f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) → (∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ logHeightSumDef (choice f u s)

def IsMvpolyPolyExistsPred296 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogMvpolyPolyNeZeroPred G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ), ¬ f.IsNcardAbsLePred4 (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.IsAbelianHeightsExistsPred148 (u i)) ∧ ∀ s, IsAbelianHeightsNeZeroPred70 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def sumDef_624 (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def IsFinrankLePred36 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AbelianHeightsNs180 F δ, f.PolynomialRingsNs74 → f.IsNcardAbsLePred4 (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 (sumDef_624 B δ d)

def ArtinGaloisStruct282 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : AbelianHeightsNs180 F δ, IsAbelianHeightsLePred78 f → f.IsNcardAbsLePred4 (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : AbelianHeightsNs180 F δ, f.IsNcardAbsLePred4 (B δ + 2)

def IsMvpolyPolyLogHeightExistsPred40 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ IsWeightedHomogMvpolyPolyNeZeroPred G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + 1 / ((n : ℝ) + 1) * logHeightSumDef x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def IsMvpolyPolyLogHeightExistsPred26 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ IsWeightedHomogMvpolyPolyNeZeroPred G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, IsAbelianHeightsNeZeroPred70 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_50 x) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 x + 1 / ((n : ℝ) + 1) * logHeightSumDef x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
