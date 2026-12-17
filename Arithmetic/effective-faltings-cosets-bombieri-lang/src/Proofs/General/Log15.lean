module
public import Proofs.Prime.PrimeFinsetSum
public import Proofs.NumberField.NumberFieldPolyFinrank6
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

def logDef_6 : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ aux_sym_4087 ((Nat.factorial n : ℤ) + b).natAbs

def auxDef_11692 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ aux_sym_4087 ((a : ℤ) ^ n + b).natAbs

def auxDef_2357 : Prop := ∀ m : ℕ, aux_sym_9553 m ≤ 4 ^ aux_sym_4087 m

def logDef_68 : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def AuxNs4511 : Prop :=
  auxDef_2357 → logDef_68 → (∃ K, auxDef_5634 1 K) →
    logDef_6

def auxDef_2515 : Prop := auxDef_2357 → auxDef_4880 → auxDef_11692

end aux_sym_5167.AuxNs3164
