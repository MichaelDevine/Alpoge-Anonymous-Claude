module
public import Proofs.General.AuxLemmas1115
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

def auxDef_10715 (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def auxDef_1339 (B : ℕ) : Prop :=
  ∀ n m : ℕ, primeDef_187 n → auxDef_3499 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def AuxNs814 : Prop :=
  ∀ K : ℕ, auxDef_1049 (1 / 10) K → auxDef_1339 ((K + 1) ^ 14)

end aux_sym_5167.AuxNs3164.AuxNs3439
