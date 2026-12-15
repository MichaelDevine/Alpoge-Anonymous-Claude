module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1908
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries

open AbcStatement

def IsCoprimeLePred20 (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → coreArithmeticDef_1908 g N ≤ k →
    (N : ℝ) ≤ C g k * (naturalRadical N : ℝ) ^ (κ g k)

def IsCoprimeLePred10 (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → coreArithmeticDef_1908 g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def IsLogPrimeCoprimeExistsPred8 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → coreArithmeticDef_1908 g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def sumDef_268 (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def sumDef_310 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ sumDef_268 κ k + g

def linearRecurrenceDef_56 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (sumDef_268 κ k) 1 + Nat.log 2 (max (sumDef_310 C κ g k) 1) + 1

def linearRecurrenceDef_40 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (sumDef_310 C κ g k) 1) + 1 + 2 * max (sumDef_268 κ k) 1

def IsLinearRecurrenceLePred16 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → IsAbsSumProdEqZeroPred n (κ n) (C n)) →
    IsCoprimeLePred20 (fun _ k ↦ sumDef_268 κ k) (sumDef_310 C κ)

def IsLinearRecurrenceLePred22 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → IsAbsSumProdEqZeroPred n (κ n) (C n)) →
    IsCoprimeLePred10 (linearRecurrenceDef_56 C κ)

def IsLinearRecurrenceLePred20 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → IsAbsSumProdEqZeroPred n (κ n) (C n)) →
    IsLogPrimeCoprimeExistsPred8 (linearRecurrenceDef_40 C κ)

def IsComputableEqPred106 : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (sumDef_310 C κ) ∧ Computable₂ (linearRecurrenceDef_56 C κ) ∧
      Computable₂ (linearRecurrenceDef_40 C κ)

def IsLinearRecurrenceLePred12 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → IsAbsSumProdEqZeroPred n (κ n) (C n)) → IsCardSumExistsPred2 →
    IsCoprimeLePred20 (fun _ k ↦ sumDef_268 κ k) (sumDef_310 C κ)

def IsLinearRecurrenceEqPred112 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, IsCoprimeLePred20 κ C →
    IsCoprimeLePred10 (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def IsLinearRecurrenceEqPred234 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, IsCoprimeLePred20 κ C →
    IsLogPrimeCoprimeExistsPred8 (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end Corollaries
