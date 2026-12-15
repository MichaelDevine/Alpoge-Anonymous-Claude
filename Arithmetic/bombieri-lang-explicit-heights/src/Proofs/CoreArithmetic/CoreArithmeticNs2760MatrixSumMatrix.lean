import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Matrix

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760

variable {N R : ℕ}

def matrixSumMatrixDef_8 (s : Fin R → Space2 N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def matrixDef_116 (y : Space2 N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def detSumMatrixDef (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760
