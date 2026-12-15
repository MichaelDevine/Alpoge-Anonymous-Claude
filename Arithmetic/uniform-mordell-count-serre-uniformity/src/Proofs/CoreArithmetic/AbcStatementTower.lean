module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def IsCoreArithmeticEqPred1682 : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)

def IsCoreArithmeticEqPred1212 : Prop := ∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end AbcStatement
