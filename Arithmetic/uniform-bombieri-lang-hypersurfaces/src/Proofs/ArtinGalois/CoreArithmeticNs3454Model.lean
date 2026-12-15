module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisStruct84
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open NumberField Height Module

def IsModel (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def IsMvpolyPolyMvpolyExistsPred2 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IsModel F K n t y c ∧ logHeight c ≤ h

def IsAbelianHeightsExistsPred270 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], ArtinGaloisStruct84 F K → genus F K = g → (IsValAbsExistsPred6 F K).encard ≤ B

def SmallModel : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], ArtinGaloisStruct84 F K → genus F K = g →
    (N : ℕ∞) < (IsValAbsExistsPred6 F K).encard → IsMvpolyPolyMvpolyExistsPred2 F K n (C * (1 + Real.log |(discr F : ℝ)|))

def PolynomialRingsNs518 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], ArtinGaloisStruct84 F K → genus F K = g →
    (IsValAbsExistsPred6 F K).encard ≤ B

def IsWittSubspaceEqPred4 (𝒟 : Set ℕ) : Prop := Arithmetic2.V.IsLogHeightDiscrFinrankExistsPred12 𝒟 fun C L => C * (1 + L)

def MatrixLinearNs1664 : Prop := ∀ d : ℕ, Arithmetic2.V.IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C

end Arithmetic2.CoreArithmeticNs3454
