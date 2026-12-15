import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixSumMatrix

namespace CoreArithmeticNs2522

open Matrix

def IsMatrixDetExistsPred8 {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧
    (∀ z ∈ matrixMatrixDef_12 Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ AbelianHeightsNs294 H Ω ∧ IsMatrixExistsPred240 R Ω

def IsComputableExistsPred112 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, IsSchemesCurvesPropPred70 n (IsMatrixDetExistsPred8 (H n) (R n))

def IsCoreArithmeticEqPred1104 : Prop := WittSubspaceNs424.IsComputableExistsPred134 → IsComputableExistsPred112 ∧ IsComputableCardExistsPred2

end CoreArithmeticNs2522
