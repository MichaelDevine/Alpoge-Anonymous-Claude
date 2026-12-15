module
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

namespace AbcStatement

def IsCoreArithmeticEqPred500 : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (10 ^ 6 * (n + 2)) : ℕ)

def IsCoreArithmeticEqPred2102 : Prop := ∀ d t : ℕ, ArtinGaloisNs1958 d (1 / (t + 1)) (tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement
