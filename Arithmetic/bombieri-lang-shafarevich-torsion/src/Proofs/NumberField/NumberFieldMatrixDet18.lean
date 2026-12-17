import Proofs.NumberField.NumberFieldMatrixDet15

namespace AuxNs4304

open Matrix NumberField SchemeGaloisNs

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def matrixComplexDef_178 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => matrixComplexDef_84 Ω).submatrix finProdFinEquiv.symm id

def AuxNs2025 (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := AuxNs2092.K.aux_sym_4990 W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ auxDef_170 W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def numberFieldMatrixFinrankDef_17 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → numberFieldFinrankDef_82 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, AuxNs6634 Λ Ω ∧ ∀ W, AuxNs2025 (matrixComplexDef_178 Ω) W →
    ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end AuxNs4304
