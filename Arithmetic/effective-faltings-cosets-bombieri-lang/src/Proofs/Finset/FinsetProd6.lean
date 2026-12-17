module
public import Proofs.Prime.PrimeFinsetSum
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

def finsetProdDef_25 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (prodDef_55 m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def AuxNs5394 : Prop :=
  ∀ m : ℕ, 0 < m → prodDef_55 m * aux_sym_9553 m ^ 2 ≤ m ^ 2

def AuxNs5331 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), aux_sym_9553 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_sym_9553 (f i)

def finsetProdDef_28 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ aux_sym_9553 (∏ m ∈ Finset.Ioc n (n + k), m)

def auxDef_13477 : Prop := polyEvalDef_38 → finsetProdDef_28

def AuxNs2033 : Prop :=
  AuxNs5394 → AuxNs5331 → finsetProdDef_28 → finsetProdDef_25

end aux_sym_5167.AuxNs3164
