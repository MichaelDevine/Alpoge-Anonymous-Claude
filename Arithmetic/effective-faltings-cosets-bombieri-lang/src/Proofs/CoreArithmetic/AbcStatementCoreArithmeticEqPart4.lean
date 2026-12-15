module
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

namespace AbcStatement

def IsCoreArithmeticEqPred820 : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (36 * n + 180) : ℕ)

def IsLogCoprimeLePred6 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  144 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (naturalRadical (a * b * c)) ≤ 36 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 144)

end AbcStatement
