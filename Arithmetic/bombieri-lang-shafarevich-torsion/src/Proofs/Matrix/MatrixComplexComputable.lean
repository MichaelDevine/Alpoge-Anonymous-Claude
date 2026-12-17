import Proofs.NumberField.NumberFieldMatrixDet15

namespace AuxNs4304

open Matrix

def auxDef_5869 (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def matrixComplexDef_25 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (auxDef_5869 h) (auxDef_5869 h)

def matrixComplexComputableDef_3 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankDef_82 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, AuxNs6634 Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    numberFieldFinrankDef_82 (H n) P → ∃ Λ', P Λ' ∧ linearMapComplexDef_27 Λ' (auxDef_170 (matrixComplexDef_25 Ω))

end AuxNs4304
