import Proofs.WittSubspace.WittSubspaceNs972NormLeSum
import Proofs.CoreArithmetic.ExplicitBoundsCombinatoricsGraphIff
import Proofs.MatrixLinear.ExplicitBoundsMatrixLinearEq
import Proofs.PolynomialRings.WittSubspaceDegreeNs4ArithmeticAbsSumLe

namespace ExplicitBounds

theorem witt_mvpoly_poly_lt_lem_2 : WittSubspaceNs940.IsWittMvpolyPolyEqPred :=
  WittSubspaceNs972.core_arithmetic_eq_lem_14920

theorem core_arithmetic_eq_lem_16928 : MatrixDetCardStruct :=
  ExplicitBounds.matrix_linear_eq_lem_7260 ExplicitBounds.card_lt_lem_22

theorem core_arithmetic_eq_lem_5490 :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      WittSubspaceNs940.IsCardLePred116 p K :=
  WittSubspaceDegreeNs4.prime_eq_lem_28

end ExplicitBounds
