module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

def IsProdExistsPred20 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (IsProdLePred20 m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def CoreArithmeticNs3148 : Prop :=
  ∀ m : ℕ, 0 < m → IsProdLePred20 m * naturalRadical m ^ 2 ≤ m ^ 2

def CoreArithmeticNs3102 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), naturalRadical (∏ i ∈ s, f i) ≤ ∏ i ∈ s, naturalRadical (f i)

def IsProdExistsPred24 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ naturalRadical (∏ m ∈ Finset.Ioc n (n + k), m)

def IsCoreArithmeticEqPred2898 : Prop := IsSeparableNatDegAbsExistsPred8 → IsProdExistsPred24

def CoreArithmeticNs1130 : Prop :=
  CoreArithmeticNs3148 → CoreArithmeticNs3102 → IsProdExistsPred24 → IsProdExistsPred20

end Arithmetic2.CoreArithmeticNs1844
