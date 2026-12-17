module
public import Proofs.Matrix.MatrixZmodPrimeEq14

@[expose] public section

namespace AuxNs3019

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem zmod_complex_eq_of_matrix_lem (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * ZMod.stdAddChar (matrixTraceZmodDef_2 Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * ZMod.stdAddChar (matrixTraceZmodDef_2 Y Z) * f Z =
      ZMod.stdAddChar (matrixTraceZmodDef_2 Y (X + Z)) * f Z := by
    intro Y Z
    rw [eq_of_matrix_zmod_lem_32, AddChar.map_add_eq_mul, eq_of_matrix_zmod_lem_42 X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, zmod_complex_eq_zero_lem_7, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end AuxNs3019
