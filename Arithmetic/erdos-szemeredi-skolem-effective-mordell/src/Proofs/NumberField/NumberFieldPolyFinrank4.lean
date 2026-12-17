module
public import Proofs.NumberField.NumberFieldPolyFinrank2

@[expose] public section

namespace aux_sym_5167.AuxNs4620.AuxNs3439

open NumberField Height Real Module Polynomial aux_sym_5167.AuxNs4620

def numberFieldPolyFinrankDef_64 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, auxDef_10682 N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (polyEvalDef_37 N f).encard ≤ B N s d

def auxDef_6152 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, AuxNs5459 N (k + 2) → finsetDef_298 N k e (S N k e)

def auxDef_158 (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ →
    ∀ (x₀ : L) (Y : Finset L), prodDef_77 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, prodDef_77 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_77 ρ x₀ = prodDef_77 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + sumDef_41 ρ + e)) →
      Y.card ≤ B

def auxDef_6357 (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, AuxNs5459 N (k + 2) → auxDef_158 N k e K (U N k e K)

def finsetSumDef_86 (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def aux_decl_518 (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end aux_sym_5167.AuxNs4620.AuxNs3439
