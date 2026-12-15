module
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphEqPart2

@[expose] public section

namespace Corollaries

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem sum_zmod_eq_of_matrix_lem (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * ZMod.stdAddChar (matrixZmodMatrixDef_16 Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * ZMod.stdAddChar (matrixZmodMatrixDef_16 Y Z) * f Z =
      ZMod.stdAddChar (matrixZmodMatrixDef_16 Y (X + Z)) * f Z := by
    intro Y Z
    rw [combinatorics_graph_eq_of_matrix_zmod_lem_12, AddChar.map_add_eq_mul, matrix_zmod_eq_lem_26 X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, zmod_eq_zero_of_sum_lem_16, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end Corollaries
