import Proofs.General.AuxLemmas407

noncomputable section

open Matrix

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36

variable {N R : ℕ}

def matrixComplexSumDef_7 (s : Fin R → AuxStruct22 N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def matrixComplexDef_23 (y : AuxStruct22 N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def matrixDetComplexDef_35 (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36
