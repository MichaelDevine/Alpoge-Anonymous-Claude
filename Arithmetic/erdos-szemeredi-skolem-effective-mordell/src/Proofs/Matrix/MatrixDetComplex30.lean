import Proofs.NumberField.NumberFieldMatrixDet15
import Proofs.NumberField.NumberFieldMatrixDet

namespace AuxNs4304

open Matrix

def matrixDetComplexDef_6 {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, AuxNs2092.K.aux_sym_4990 Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧
    (∀ z ∈ auxDef_170 Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ AuxNs3430 H Ω ∧ matrixComplexListDef R Ω

def computableListDef_9 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, numberFieldFinrankDef_82 n (matrixDetComplexDef_6 (H n) (R n))

def auxDef_5302 : Prop := AuxNs2565.computableDef_110 → computableListDef_9 ∧ complexComputableFinsetDef

end AuxNs4304
