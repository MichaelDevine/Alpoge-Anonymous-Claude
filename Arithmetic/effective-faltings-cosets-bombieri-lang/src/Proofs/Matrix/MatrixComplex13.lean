import Proofs.Scheme.SchemeGaloisIntermediateField4
import Proofs.Computability.ComputableListOption5

namespace AuxNs4304

open Matrix

def auxDef_5869 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def matrixComplexDef_25 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (auxDef_5869 h) (auxDef_5869 h)

end AuxNs4304
