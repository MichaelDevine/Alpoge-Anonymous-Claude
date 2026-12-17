module
public import Proofs.NumberField.NumberFieldPolyFinrank4
public import Proofs.NumberField.NumberFieldFinrankLog11

@[expose] public section

namespace aux_sym_5167.AuxNs4620.AuxNs3439

def auxDef_1451 (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def auxDef_8491 (N k : ℕ) : ℕ := N * (k + 2).choose 2

def auxDef_14127 (N k : ℕ) : ℕ := 3 * (3 * k + 4) * auxDef_8491 N k

def auxDef_8090 (N k K : ℕ) : ℕ := 3 * auxDef_8491 N k * (auxDef_1451 k + K * (3 * k + 4))

def auxDef_1667 (N k e K C : ℕ) : ℕ :=
  3 * auxDef_8491 N k * (auxDef_1451 k * e + 2 * (auxDef_8090 N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module aux_sym_5167.AuxNs4620

def numberFieldFinrankDef_96 : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), auxDef_1262 ρ →
    prodDef_77 ρ x ≠ 0 → prodDef_77 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      sumDef_93 (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀) ≤ auxDef_1451 k * (auxDef_13439 ρ x + finrank ℚ L)

def numberFieldFinrankLogDef_5 : Prop :=
  ∀ N k e K C : ℕ, AuxNs5459 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ → ∀ (x₀ : L) (x : Fin (auxDef_8090 N k K + 1) → L), prodDef_77 ρ x₀ ≠ 0 →
      (∀ i, prodDef_77 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_77 ρ x₀ = prodDef_77 ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + sumDef_41 ρ + e)) →
      ∑ i, auxDef_13439 ρ (x i) ≤ sumDef_93 (auxDef_7956 ρ ∪ ⋃ i, auxDef_8720 ρ (x i)) +
          1 / ((auxDef_14127 N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + sumDef_41 ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ auxDef_1667 N k e K C

def auxDef_5470 : Prop := numberFieldFinrankDef_96 → numberFieldFinrankLogDef_5

end

end aux_sym_5167.AuxNs4620.AuxNs3439
