module
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

namespace AbcStatement

def IsCoreArithmeticEqPred2736 : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ)

def IsCoreArithmeticEqPred2346 : Prop := ∀ d t : ℕ, ArtinGaloisNs1958 d (1 / (t + 1)) (tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement
