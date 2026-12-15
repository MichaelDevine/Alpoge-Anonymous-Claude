module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs54ZmodPred16
public import Proofs.CoreArithmetic.CutOutInWeightAbsSum

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs894

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ]

def coreArithmeticDef_2930 (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def coreArithmeticDef_1378 (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : ConvexMeasureNs1988 w (Box (Sum.elim A B))) : ConvexMeasureNs1988 w (Box (Sum.elim B A)) :=
  tensorLiouvilleDef_10 (coreArithmeticDef_2930 B A) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (coreArithmeticDef_2930 B A)) y

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs894
