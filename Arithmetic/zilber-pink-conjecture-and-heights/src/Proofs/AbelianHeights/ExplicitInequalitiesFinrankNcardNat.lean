module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsRootsHyperbolic

@[expose] public section

namespace Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities

open NumberField Height Real Module Polynomial Arithmetic2.AbelianHeightsRootsNs

def IsFinrankNcardNatDegLePred (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, IsAbelianHeightsDvdPred2 N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (absDef_544 N f).encard ≤ B N s d

def IsAbelianHeightsEqPred528 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, Hyperbolic N (k + 2) → FinrankCardStruct2 N k e (S N k e)

def IsLogPrimeEqZeroPred (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ →
    ∀ (x₀ : L) (Y : Finset L), prodDef_158 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, prodDef_158 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_158 ρ x₀ = prodDef_158 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + primeSpectrumLogHeightSumDef ρ + e)) →
      Y.card ≤ B

def IsAbelianHeightsEqPred546 (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, Hyperbolic N (k + 2) → IsLogPrimeEqZeroPred N k e K (U N k e K)

def sumDef_380 (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def sumDef_98 (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities
