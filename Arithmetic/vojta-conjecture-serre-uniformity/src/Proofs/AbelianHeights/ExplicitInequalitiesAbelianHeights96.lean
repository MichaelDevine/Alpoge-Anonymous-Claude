module
public import Proofs.AbelianHeights.ExplicitInequalitiesFinrankNcardNat
public import Proofs.AbelianHeights.AbelianHeightsRootsNsLogHeightFinrank

@[expose] public section

namespace Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities

def abelianHeightsDef_96 (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def abelianHeightsDef_534 (N k : ℕ) : ℕ := N * (k + 2).choose 2

def abelianHeightsDef_856 (N k : ℕ) : ℕ := 3 * (3 * k + 4) * abelianHeightsDef_534 N k

def abelianHeightsDef_508 (N k K : ℕ) : ℕ := 3 * abelianHeightsDef_534 N k * (abelianHeightsDef_96 k + K * (3 * k + 4))

def abelianHeightsDef_118 (N k e K C : ℕ) : ℕ :=
  3 * abelianHeightsDef_534 N k * (abelianHeightsDef_96 k * e + 2 * (abelianHeightsDef_508 N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module Arithmetic2.AbelianHeightsRootsNs

def IsLogHeightFinrankNeZeroPred4 : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), IsInjEqPred ρ →
    prodDef_158 ρ x ≠ 0 → prodDef_158 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀) ≤ abelianHeightsDef_96 k * (logHeightDef_10 ρ x + finrank ℚ L)

def IsLogHeightDiscrFinrankExistsPred : Prop :=
  ∀ N k e K C : ℕ, Hyperbolic N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ → ∀ (x₀ : L) (x : Fin (abelianHeightsDef_508 N k K + 1) → L), prodDef_158 ρ x₀ ≠ 0 →
      (∀ i, prodDef_158 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_158 ρ x₀ = prodDef_158 ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ + e)) →
      ∑ i, logHeightDef_10 ρ (x i) ≤ sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ ⋃ i, IsPrimeSpectrumAbsExistsPred8 ρ (x i)) +
          1 / ((abelianHeightsDef_856 N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ abelianHeightsDef_118 N k e K C

def IsAbelianHeightsEqPred470 : Prop := IsLogHeightFinrankNeZeroPred4 → IsLogHeightDiscrFinrankExistsPred

end

end Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities
