module
public import Proofs.General.AuxLemmas1115
public import Proofs.MvPolynomial.MvpolyFinsetEval

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

def auxDef_3678 (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def auxDef_2490 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def coprimeDef_22 : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def AuxNs2559 : Prop :=
  ∀ K : ℕ → ℕ, auxDef_4824 K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def auxDef_3353 : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def AuxNs497 : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    finsetSumDef_128 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def AuxNs5576 : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def AuxNs2586 : Prop :=
  ∀ κ C : ℕ, finsetSumProdDef_9 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    finsetSumDef_128 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def AuxNs2950 : Prop :=
  coprimeDef_22 → AuxNs2559 → auxDef_3353 → AuxNs497 →
    AuxNs5576 → AuxNs2586 →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), auxDef_4824 K → finsetSumProdDef_9 4 κ C →
      auxDef_2490 (auxDef_3678 (K 0) κ C)

def computableDef_145 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => auxDef_3678 p.1 p.2.1 p.2.2

end aux_sym_5167.AuxNs3164.AuxNs3439
