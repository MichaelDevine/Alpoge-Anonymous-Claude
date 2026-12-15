module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrum6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Height IsDedekindDomain Real Module Polynomial Arithmetic2.AbelianHeightsNs152

def Hyperbolic (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def IsAbelianHeightsDvdPred2 (N s : ℕ) : Prop := if N ∣ s then Hyperbolic N (s - 1) else Hyperbolic N s

def absDef_544 {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def IsFinrankNcardNatDegExistsPred : Prop :=
  ∀ N s d : ℕ, IsAbelianHeightsDvdPred2 N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (absDef_544 N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def InjMvpolyPolyStruct (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def IsInjEqPred (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (InjMvpolyPolyStruct ρ)

def prodDef_158 (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - InjMvpolyPolyStruct ρ a)

def IsProdLtPred6 (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - InjMvpolyPolyStruct ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - InjMvpolyPolyStruct ρ p.1)⁻¹ - (x - InjMvpolyPolyStruct ρ p.2)⁻¹)

variable [NumberField L]

def logHeightDef_10 (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - InjMvpolyPolyStruct ρ a)⁻¹

def primeSpectrumLogHeightSumDef (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def IsPrimeSpectrumAbsExistsPred6 (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ valPrimeSpectrumDef_6 v (InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b) ≠ 0}

def IsPrimeSpectrumAbsExistsPred8 (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, valPrimeSpectrumDef_6 v (x - InjMvpolyPolyStruct ρ a) ≠ 0}

def sumPrimeSpectrumDef_2 (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, logNorm v

end Roots

def FinrankCardStruct2 (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, prodDef_158 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * prodDef_158 ρ x) →
      X.card ≤ B

def MatrixLinearNs30 (N k e : ℕ) : Prop := ∃ B : ℕ, FinrankCardStruct2 N k e B

def IsLogHeightDiscrFinrankExistsPred14 (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ →
    ∀ (x₀ : L) (Y : Finset L), prodDef_158 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, prodDef_158 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_158 ρ x₀ = prodDef_158 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + primeSpectrumLogHeightSumDef ρ + e)) →
      Y.card ≤ B

end Arithmetic2.AbelianHeightsRootsNs
