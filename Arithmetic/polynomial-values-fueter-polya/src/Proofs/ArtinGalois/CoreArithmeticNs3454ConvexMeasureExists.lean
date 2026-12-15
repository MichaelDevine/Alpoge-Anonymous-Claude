module
public import Proofs.ArtinGalois.CoreArithmeticNs3454Model
public import Proofs.ArtinGalois.CoreArithmeticNs3454FinrankNcardStruct2
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightExists

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open NumberField Height Module

def IsConvexMeasureExistsPred10 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], ArtinGaloisStruct84 F K → genus F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IsModel F K n t y c

def FinrankStruct88 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), IsModel F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def ArtinGaloisStruct420 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → IsMvpolyPolyMvpolyExistsPred2 F K n h → IsMvpolyPolyMvpolyExistsPred2 F K n' h

def IsLogHeightDiscrFinrankExistsPred38 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    ArtinGaloisStruct84 F K → genus F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IsModel F K n t y c →
      {O ∈ IsValAbsExistsPred6 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def IsLogHeightFinrankNcardExistsPred2 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    ArtinGaloisStruct84 F K → genus F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IsModel F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ IsValAbsExistsPred6 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        IsMvpolyPolyMvpolyExistsPred2 F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def FinrankNcardValStruct4 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], ArtinGaloisStruct84 F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ IsValAbsExistsPred6 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def CoreArithmeticNs2658 : Prop := FinrankNcardValStruct2 → FinrankNcardValStruct4

def IsWittSubspaceEqPred762 : Prop := IsConvexMeasureExistsPred10 → FinrankStruct88 → ArtinGaloisStruct420 → FinrankNcardValStruct4 → Arithmetic2.PolynomialRingsNs518.IsLogHeightFinrankNcardExistsPred →
  (∀ d : ℕ, IsLogHeightDiscrFinrankExistsPred38 {d}) → (∀ d : ℕ, IsLogHeightFinrankNcardExistsPred2 {d}) → IsAbelianHeightsExistsPred270

def IsArtinGaloisEqPred632 : Prop := IsConvexMeasureExistsPred10 → ArtinGaloisStruct420 → IsLogHeightDiscrFinrankExistsPred38 Set.univ → IsLogHeightFinrankNcardExistsPred2 Set.univ → SmallModel

end Arithmetic2.CoreArithmeticNs3454
