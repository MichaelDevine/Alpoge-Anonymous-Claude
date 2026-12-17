module
public import Proofs.Matrix.MatrixComplexExp6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixDef_286 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

def matrixComplexMultisetDef (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i, matrixComplexMultisetDef_5 (S i) τ (a i) (z i)

def sumDef_167 (a : Fin 4 → Fin g → ℝ) (α : Fin g → Fin 2) : Fin 4 → Fin g → ℝ :=
  fun i j => ∑ k, matrixDef_286 i k * a k j + ((α j : ℕ) : ℝ) / 2

def complexSumDef_6 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) : Fin 4 → Fin g → ℂ :=
  fun i j => ∑ k, (matrixDef_286 i k : ℂ) * z k j + ((β j : ℕ) : ℂ) / 2

def complexExpSumDef_2 (a : Fin 4 → Fin g → ℝ) (β : Fin g → Fin 2) : ℂ :=
  ((2 : ℂ) ^ g)⁻¹ * exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * a 0 j))

end aux_sym_5167.aux_sym_6953
