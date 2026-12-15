module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.CoreArithmeticNs1844LogExistsPred2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CardProdExists

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

open scoped Nat

def coreArithmeticDef_896 (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def coreArithmeticDef_2020 (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def coreArithmeticDef_1924 (m k : ℕ) : ℕ := (1 + k * m) ^ k

def coreArithmeticDef_838 (m k K₀ : ℕ) : ℕ :=
  (1 + coreArithmeticDef_1924 m k) *
    ((K₀ + 1) ^ k * (coreArithmeticDef_1924 m k * k ^ k) ^ (k + 1)) ^ k

def coreArithmeticDef_410 (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def coreArithmeticDef_1722 (m k K₀ : ℕ) : ℕ :=
  4 * coreArithmeticDef_838 m k K₀ * coreArithmeticDef_410 k ^ 2 + 2 * k ^ k

def sumDef_372 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), coreArithmeticDef_1722 m k (K (k - 1))

def IsLogNeZeroPred2 (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (abelianHeightsDef_350 ((n ! : ℤ) + b).natAbs : ℝ)

def IsCoreArithmeticNeZeroPred2 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * abelianHeightsDef_350 ((a : ℤ) ^ n + b).natAbs

def IsCardProdExistsPred8 (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def IsCardProdLePred (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ coreArithmeticDef_1722 m k (K (k - 1))

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
