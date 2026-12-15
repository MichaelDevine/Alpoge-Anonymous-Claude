module
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix596

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixMatrixDef_178 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixDef_580 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem core_arithmetic_eq_of_matrix_lem_454 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    IsMatrixSumLePred2 (matrixMatrixDef_178 τ) = τ := by
  ext i j
  rw [matrix_linear_le_lem_1050]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [matrixMatrixDef_178, h.le, not_le.2 h, h.ne]
  · simp only [matrixMatrixDef_178, le_refl, dite_true, ite_true]
    ring
  · simp [matrixMatrixDef_178, h.le, not_le.2 h, h.ne, hτ.apply i j]

def matrixDef_718 (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : matrixDef_596 g → ℂ) : matrixDef_596 g → ℂ :=
  fun o => o.elim (x none * factor (matrixDef_182 x)) fun p => matrixMatrixDef_178 (act (matrixDef_182 x)) p

theorem core_arithmetic_eq_of_matrix_lem_644 {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : matrixDef_596 g → ℂ) :
    matrixDef_182 (matrixDef_718 act factor x) = act (matrixDef_182 x) := by
  exact core_arithmetic_eq_of_matrix_lem_454 (hact _ (matrix_exists_lem_10 _))

theorem core_arithmetic_eq_of_matrix_lem_500 (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : matrixDef_596 g → ℂ) :
    matrixDef_718 act factor x none = x none * factor (matrixDef_182 x) := rfl

def matrixDetAbsDef (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def matrixMatrixDef_308 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def matrixDef_376 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end Arithmetic2.AbelianHeights
