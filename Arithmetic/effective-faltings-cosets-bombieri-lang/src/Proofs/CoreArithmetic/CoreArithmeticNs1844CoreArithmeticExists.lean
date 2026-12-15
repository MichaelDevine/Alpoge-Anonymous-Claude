module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702
public import Proofs.PolynomialRings.CorollariesSumNeZero

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

def IsCoreArithmeticExistsPred348 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def IsCoreArithmeticEqPred2366 : Prop := IsSumExistsPred140 → IsCoreArithmeticExistsPred348

end Arithmetic2.CoreArithmeticNs1844
