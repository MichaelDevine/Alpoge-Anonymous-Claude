module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsRootsHyperbolic
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Height IsDedekindDomain Real Module Arithmetic2.AbelianHeightsNs152

def LogHeightFinrankStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), IsInjEqPred ρ → prodDef_158 ρ x ≠ 0 →
    logHeight₁ x ≤ logHeightDef_10 ρ x + finrank ℚ L * log 2 ∧
      primeSpectrumLogHeightSumDef ρ ≤ 3 * (k + 1) * (logHeightDef_10 ρ x + finrank ℚ L * log 2)

def PrimeSpectrumStruct2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), IsInjEqPred ρ → prodDef_158 ρ x ≠ 0 → prodDef_158 ρ x₀ ≠ 0 →
    z ^ N * prodDef_158 ρ x₀ = prodDef_158 ρ x → v ∉ IsPrimeSpectrumAbsExistsPred6 ρ → v ∉ IsPrimeSpectrumAbsExistsPred8 ρ x₀ → v ∈ IsPrimeSpectrumAbsExistsPred8 ρ x →
    ∀ m : ℤ, (∀ a, m ≤ valPrimeSpectrumDef_6 v (x - InjMvpolyPolyStruct ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        valPrimeSpectrumDef_6 v (IsProdLtPred6 ρ x) - ((k + 3).choose 2 : ℤ) * m

def PrimeSpectrumSumStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), IsInjEqPred ρ → prodDef_158 ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ valPrimeSpectrumDef_6 v (x - InjMvpolyPolyStruct ρ a)⁻¹) →
      (w v : ℤ) ≤ valPrimeSpectrumDef_6 v (IsProdLtPred6 ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * logNorm v ≤
      ((k + 3).choose 2 : ℝ) * logHeightDef_10 ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def FinrankStruct154 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), IsInjEqPred ρ →
    prodDef_158 ρ x ≠ 0 → prodDef_158 ρ x₀ ≠ 0 → z ^ N * prodDef_158 ρ x₀ = prodDef_158 ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * logHeightDef_10 ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def IsAbelianHeightsEqPred426 : Prop := PrimeSpectrumStruct2 → PrimeSpectrumSumStruct → FinrankStruct154

def PrimeSpectrumLogHeightAbsStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), sumPrimeSpectrumDef_2 {v : HeightOneSpectrum (𝓞 L) | valPrimeSpectrumDef_6 v y ≠ 0} ≤
    2 * logHeight₁ y

def IsAbelianHeightsEqPred566 : Prop := PrimeSpectrumLogHeightSumStruct4 → PrimeSpectrumLogHeightSumStruct2 → PrimeSpectrumAbsStruct6 → PrimeSpectrumLogHeightAbsStruct

def IsLogHeightFinrankExistsPred2 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), IsInjEqPred ρ →
    prodDef_158 ρ x ≠ 0 → prodDef_158 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀) ≤ c * (logHeightDef_10 ρ x + finrank ℚ L)

def IsAbelianHeightsEqPred598 : Prop := LogHeightFinrankStruct4 → PrimeSpectrumLogHeightAbsStruct → PrimeSpectrumAbsStruct6 → IsLogHeightFinrankExistsPred2

end Arithmetic2.AbelianHeightsRootsNs
