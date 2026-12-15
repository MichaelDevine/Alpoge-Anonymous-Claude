module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

def coreArithmeticDef_2026 (k : ℕ) : ℕ := (3600 * k) ^ 2

def coreArithmeticDef_434 (C : ℕ) : ℕ := 27 * (48 * C + 101)

def coreArithmeticDef_876 (k : ℕ) : ℕ := 2 ^ (coreArithmeticDef_434 (coreArithmeticDef_2026 k) + 2)

def IsCoreArithmeticLePred374 (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / prodDef_132 (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def IsNcardAbsExistsPred42 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n}.ncard : ℝ)

def IsLogPrimeNcardNePred (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)}.ncard : ℝ)

def CoreArithmeticNs3210 : Prop :=
  IsPolynomialRingsLePred86 → ∀ k : ℕ, IsPolynomialRingsLePred88 (1 / 64) k → IsCoreArithmeticLePred374 (coreArithmeticDef_2026 k)

def CoreArithmeticNs3122 : Prop :=
  ∀ C : ℕ, IsCoreArithmeticLePred374 C → CoreArithmeticNs3400 → CoreArithmeticNs356 → CoreArithmeticNs1112 →
    IsNcardAbsExistsPred42 (coreArithmeticDef_434 C)

def CoreArithmeticNs1876 : Prop :=
  ∀ N₀ : ℕ, IsNcardAbsExistsPred42 N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsPrimeLePred102 p n → ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)) →
      CoreArithmeticNs1112 → IsLogPrimeNcardNePred 10 (2 ^ (N₀ + 2))

def CoreArithmeticNs2840 : Prop := Computable coreArithmeticDef_876

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
