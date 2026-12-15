module
public import Proofs.PolynomialRings.CorollariesSumNeZero

@[expose] public section

namespace Corollaries

open AbcStatement

def coreArithmeticDef_1908 (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def IsCoprimeExistsPred36 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    coreArithmeticDef_1908 g N ≤ k → (N : ℝ) ≤ C * (naturalRadical N : ℝ) ^ κ

def IsCoreArithmeticEqPred1764 : Prop := IsPolynomialRingsExistsPred462 → IsCoprimeExistsPred36

def IsCoprimeExistsPred38 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → coreArithmeticDef_1908 g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def IsCoreArithmeticEqPred2948 : Prop := IsPolynomialRingsExistsPred462 → IsCoprimeExistsPred38

def IsLogPrimeCoprimeExistsPred2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    coreArithmeticDef_1908 g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def IsCoreArithmeticEqPred1760 : Prop := IsPolynomialRingsExistsPred462 → IsLogPrimeCoprimeExistsPred2

def IsCardSumExistsPred2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = coreArithmeticDef_1908 g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def IsCoreArithmeticEqPred2030 : Prop := IsPolynomialRingsExistsPred462 → IsCardSumExistsPred2 → IsCoprimeExistsPred36

def IsCoreArithmeticEqPred1144 : Prop := IsCoprimeExistsPred36 → IsCoprimeExistsPred38

def IsCoreArithmeticEqPred3060 : Prop := IsCoprimeExistsPred36 → IsLogPrimeCoprimeExistsPred2

end Corollaries
