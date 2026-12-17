module
public import Proofs.ZMod.ZmodPrimeLog4
public import Proofs.General.AuxLemmas1115

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

def auxDef_9705 (k : ℕ) : ℕ := (3600 * k) ^ 2

def auxDef_2035 (C : ℕ) : ℕ := 27 * (48 * C + 101)

def auxDef_4102 (k : ℕ) : ℕ := 2 ^ (auxDef_2035 (auxDef_9705 k) + 2)

def auxDef_10450 (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / prodDef_62 (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def auxDef_12966 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ primeDef_162 p n}.ncard : ℝ)

def primeLogDef_3 (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (auxDef_6870 p)}.ncard : ℝ)

def AuxNs5484 : Prop :=
  auxDef_6201 → ∀ k : ℕ, auxDef_6373 (1 / 64) k → auxDef_10450 (auxDef_9705 k)

def AuxNs5347 : Prop :=
  ∀ C : ℕ, auxDef_10450 C → AuxNs5784 → AuxNs696 → AuxNs2011 →
    auxDef_12966 (auxDef_2035 C)

def AuxNs3191 : Prop :=
  ∀ N₀ : ℕ, auxDef_12966 N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → primeDef_162 p n → ¬ p ^ 2 ∣ Nat.fib (auxDef_6870 p)) →
      AuxNs2011 → primeLogDef_3 10 (2 ^ (N₀ + 2))

def AuxNs4858 : Prop := Computable auxDef_4102

end aux_sym_5167.AuxNs3164.AuxNs3439
