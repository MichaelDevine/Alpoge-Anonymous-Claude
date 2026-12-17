module
public import Proofs.MvPolynomial.MvpolyFinsetEval

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

def auxDef_9109 (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def coprimeDef_29 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    auxDef_9109 g N ≤ k → (N : ℝ) ≤ C * (aux_sym_9553 N : ℝ) ^ κ

def auxDef_8160 : Prop := auxDef_12541 → coprimeDef_29

def coprimeDef_30 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → auxDef_9109 g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def auxDef_13686 : Prop := auxDef_12541 → coprimeDef_30

def primeCoprimeLogDef : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    auxDef_9109 g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def auxDef_8148 : Prop := auxDef_12541 → primeCoprimeLogDef

def finsetCardSumDef_7 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = auxDef_9109 g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def auxDef_9654 : Prop := auxDef_12541 → finsetCardSumDef_7 → coprimeDef_29

def auxDef_5420 : Prop := coprimeDef_29 → coprimeDef_30

def auxDef_14246 : Prop := coprimeDef_29 → primeCoprimeLogDef

end AuxNs3019
