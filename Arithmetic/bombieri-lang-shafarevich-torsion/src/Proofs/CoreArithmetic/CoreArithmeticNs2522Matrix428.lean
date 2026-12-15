import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220

namespace CoreArithmeticNs2522

open Matrix

def matrixDef_428 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def matrixMatrixDef_58 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (matrixDef_428 h) (matrixDef_428 h)

def IsMatrixComputableExistsPred6 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsSchemesCurvesPropPred70 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixLinearNs2824 Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    IsSchemesCurvesPropPred70 (H n) P → ∃ Λ', P Λ' ∧ IsPolynomialRingsIffPred28 Λ' (matrixMatrixDef_12 (matrixMatrixDef_58 Ω))

end CoreArithmeticNs2522
