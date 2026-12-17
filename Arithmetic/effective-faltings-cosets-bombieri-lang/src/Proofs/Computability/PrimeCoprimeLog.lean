module
public import Proofs.Prime.PrimeCoprimeLog
public import Mathlib.Computability.Partrec

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

def coprimeDef_32 (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → auxDef_9109 g N ≤ k →
    (N : ℝ) ≤ C g k * (aux_sym_9553 N : ℝ) ^ (κ g k)

def coprimeDef_14 (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → auxDef_9109 g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def primeCoprimeLogDef_3 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → auxDef_9109 g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def aux_sym_4370 (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def aux_sym_5296 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ aux_sym_4370 κ k + g

def logDef_38 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (aux_sym_4370 κ k) 1 + Nat.log 2 (max (aux_sym_5296 C κ g k) 1) + 1

def logDef_30 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (aux_sym_5296 C κ g k) 1) + 1 + 2 * max (aux_sym_4370 κ k) 1

def auxDef_9012 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → finsetSumProdDef_9 n (κ n) (C n)) →
    coprimeDef_32 (fun _ k ↦ aux_sym_4370 κ k) (aux_sym_5296 C κ)

def auxDef_11147 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → finsetSumProdDef_9 n (κ n) (C n)) →
    coprimeDef_14 (logDef_38 C κ)

def auxDef_10294 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → finsetSumProdDef_9 n (κ n) (C n)) →
    primeCoprimeLogDef_3 (logDef_30 C κ)

def computableDef_135 : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (aux_sym_5296 C κ) ∧ Computable₂ (logDef_38 C κ) ∧
      Computable₂ (logDef_30 C κ)

def auxDef_7214 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → finsetSumProdDef_9 n (κ n) (C n)) → finsetCardSumDef_7 →
    coprimeDef_32 (fun _ k ↦ aux_sym_4370 κ k) (aux_sym_5296 C κ)

def logDef_73 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, coprimeDef_32 κ C →
    coprimeDef_14 (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def logDef_147 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, coprimeDef_32 κ C →
    primeCoprimeLogDef_3 (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end AuxNs3019
