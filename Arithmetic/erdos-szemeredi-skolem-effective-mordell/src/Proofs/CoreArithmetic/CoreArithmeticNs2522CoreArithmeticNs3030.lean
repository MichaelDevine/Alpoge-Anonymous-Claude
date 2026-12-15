import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankLe

namespace CoreArithmeticNs2522

open Matrix

variable {g h : ℕ}

def CoreArithmeticNs3030 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * matrixMatrixDef_136 Ω = matrixMatrixDef_136 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def IsMatrixDetComputableExistsPred : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → MatrixLinearNs2824 Λ W → MatrixLinearNs2484 (matrixMatrixDef_136 W) j →
  CoreArithmeticNs2872 j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ (∀ z ∈ matrixMatrixDef_12 Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      CoreArithmeticNs3030 Ω W (H t).factorial

def IsFinrankMatrixComputableExistsPred : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : SchemesCurvesGaloisNs4.AlgClosureLoc10) [NumberField L]
  (z : WittSubspaceNs800 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → CoreArithmeticNs1168.K.MatrixLinearNs1282 W →
  AbelianHeightsNs294 n W → CoreArithmeticNs3030 z.Ω W k → AbelianHeightsNs294 (H n) z.Ω

end CoreArithmeticNs2522
