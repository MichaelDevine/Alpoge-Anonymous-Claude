module
public import Proofs.Prime.PrimeFinsetSum
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

def auxDef_4833 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ primeDef_187 n ∧ primeDef_187 (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def auxDef_1954 : Prop := {n : ℕ | auxDef_3499 3 n ∧ auxDef_3499 3 (n + 2)}.Finite

def AuxNs5353 : Prop := ∀ n : ℕ, primeDef_187 n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def AuxNs2625 : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def logDef_28 : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def AuxNs5956 : Prop := AuxNs2625 → logDef_28

def AuxNs5453 : Prop :=
  ∀ ε K : ℝ, 0 < ε → NaturalInequalityAtInternal ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def AuxNs2180 : Prop :=
  AuxNs5353 → logDef_28 → AuxNs5453 → aux_decl_844 → auxDef_4833

def auxDef_4014 : Prop := (∃ K, auxDef_1049 (1 / 10) K) → auxDef_1954

end aux_sym_5167.AuxNs3164
