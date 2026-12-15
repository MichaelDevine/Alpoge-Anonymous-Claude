module
public import Proofs.CoreArithmetic.AbcStatementTower
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

namespace AbcStatement

def IsCoreArithmeticEqPred688 : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (tower (100 * (d + 1)) (d + n) : ℕ)

end AbcStatement
