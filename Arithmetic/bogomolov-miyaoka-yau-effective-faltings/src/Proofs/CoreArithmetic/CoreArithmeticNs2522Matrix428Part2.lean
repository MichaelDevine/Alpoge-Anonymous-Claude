import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.LinearRecurrence.LinearRecurrenceNatNs4NatComputableEq784

namespace CoreArithmeticNs2522

open Matrix

def matrixDef_428 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def matrixMatrixDef_58 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (matrixDef_428 h) (matrixDef_428 h)

end CoreArithmeticNs2522
