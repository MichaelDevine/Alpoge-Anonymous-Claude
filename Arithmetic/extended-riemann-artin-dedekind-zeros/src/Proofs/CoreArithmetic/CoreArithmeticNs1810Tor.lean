module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.matrixDef_868 S t - d.deg S + d.deg (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def IsMatrixLtPred10 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def matrixDef_716 {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def sumDef_388 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_716 (κ := κ) j)

end ArtinDedekindLSeries.CoreArithmeticNs1810
