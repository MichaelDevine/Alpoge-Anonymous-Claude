module
public import Proofs.General.AuxLemmas1115
public import Proofs.General.Log15
public import Proofs.Finset.FinsetCardProd6

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

open scoped Nat

def auxDef_4248 (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def auxDef_9675 (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def auxDef_9190 (m k : ℕ) : ℕ := (1 + k * m) ^ k

def auxDef_3956 (m k K₀ : ℕ) : ℕ :=
  (1 + auxDef_9190 m k) *
    ((K₀ + 1) ^ k * (auxDef_9190 m k * k ^ k) ^ (k + 1)) ^ k

def auxDef_1909 (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def auxDef_8174 (m k K₀ : ℕ) : ℕ :=
  4 * auxDef_3956 m k K₀ * auxDef_1909 k ^ 2 + 2 * k ^ k

def finsetSumDef_84 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), auxDef_8174 m k (K (k - 1))

def logDef_11 (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (aux_sym_4087 ((n ! : ℤ) + b).natAbs : ℝ)

def auxDef_1144 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * aux_sym_4087 ((a : ℤ) ^ n + b).natAbs

def finsetCardProdDef_3 (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def finsetCardProdDef_4 (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ auxDef_8174 m k (K (k - 1))

end aux_sym_5167.AuxNs3164.AuxNs3439
