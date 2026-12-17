module
public import Proofs.Derivation.DerivationMatrixDet4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexDef_112 (τ : Matrix (Fin g) (Fin g) ℂ) : auxDef_8359 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem eq_of_matrix_complex_lem_151 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    matrixComplexSumDef_14 (matrixComplexDef_112 τ) = τ := by
  ext i j
  rw [le_of_complex_lem_50]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [matrixComplexDef_112, h.le, not_le.2 h, h.ne]
  · simp only [matrixComplexDef_112, le_refl, dite_true, ite_true]
    ring
  · simp [matrixComplexDef_112, h.le, not_le.2 h, h.ne, hτ.apply i j]

def matrixComplexDef_155 (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : optionDef_95 g → ℂ) : optionDef_95 g → ℂ :=
  fun o => o.elim (x none * factor (matrixDef_67 x)) fun p => matrixComplexDef_112 (act (matrixDef_67 x)) p

theorem eq_of_matrix_complex_lem_218 {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : optionDef_95 g → ℂ) :
    matrixDef_67 (matrixComplexDef_155 act factor x) = act (matrixDef_67 x) := by
  exact eq_of_matrix_complex_lem_151 (hact _ (of_complex_lem_51 _))

theorem eq_of_matrix_complex_lem_167 (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : optionDef_95 g → ℂ) :
    matrixComplexDef_155 act factor x none = x none * factor (matrixDef_67 x) := rfl

def matrixComplexDef_99 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def matrixComplexDef_208 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def matrixComplexDef_68 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end aux_sym_5167.aux_sym_6953
