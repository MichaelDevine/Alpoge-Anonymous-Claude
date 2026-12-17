module
public import Proofs.General.AuxLemmas1115
public import Proofs.General.Log13

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

def auxDef_12560 (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def auxDef_13259 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def auxDef_9726 (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ primeDef_187 n ∧ primeDef_187 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def auxDef_3774 (B : ℕ) : Prop := ∀ n : ℕ, auxDef_3499 3 n → auxDef_3499 3 (n + 2) → n ≤ B

def AuxNs5812 : Prop :=
  AuxNs5353 → logDef_28 → AuxNs5453 →
    ∀ j K x : ℕ, NaturalInequalityAtInternal (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ primeDef_187 n ∧ primeDef_187 (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def AuxNs692 : Prop :=
  ∀ K : ℕ, auxDef_1049 (1 / 10) K → auxDef_3774 ((5 * K) ^ 4)

def AuxNs1979 : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (auxDef_12560 K)

end aux_sym_5167.AuxNs3164.AuxNs3439
