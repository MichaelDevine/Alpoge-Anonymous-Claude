import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220

namespace CoreArithmeticNs2522

open Matrix NumberField SchemesCurvesGaloisNs4

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def matrixMatrixDef_264 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => matrixMatrixDef_136 Ω).submatrix finProdFinEquiv.symm id

def IsForm (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := CoreArithmeticNs1168.K.MatrixLinearNs1282 W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ matrixMatrixDef_12 W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def IsDiscrFinrankMatrixExistsPred4 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → IsSchemesCurvesPropPred70 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixLinearNs2824 Λ Ω ∧ ∀ W, IsForm (matrixMatrixDef_264 Ω) W →
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end CoreArithmeticNs2522
