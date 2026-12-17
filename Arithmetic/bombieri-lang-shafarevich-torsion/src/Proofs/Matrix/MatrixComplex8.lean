import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixComplexNorm5

namespace AuxNs4304.AuxNs98.AuxNs962

open AuxNs2092.K

variable {g M N c : ℕ}

def auxDef_10543 (c₀ : 0 < c) (h : c * M = N) (b : aux_sym_6119 (Fin g) M) : aux_sym_6119 (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem aux_eq_lem_3121 (c₀ : 0 < c) (h : c * M = N) (b : aux_sym_6119 (Fin g) M) : aux_sym_283 (auxDef_10543 c₀ h b) = aux_sym_283 b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [aux_sym_283, auxDef_10543, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem eq_of_matrix_complex_lem_273 (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_6119 (Fin g) M)
    (x : V (Fin g)) : matrixComplexDef_182 M Ω b ((c : ℝ) • x) = matrixComplexDef_182 N Ω (auxDef_10543 c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [matrixComplexDef_182, aux_sym_296, aux_sym_288, Matrix.of_apply, aux_eq_lem_3121, e]

theorem eq_of_matrix_complex_lem_31 (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : Ω.IsSymm)
    (b : aux_sym_6119 (Fin g) 8) : aux_sym_1156 8 Ω b = aux_sym_296 N Ω 0 (auxDef_10543 c₀ h b) := by
  simp [aux_sym_1156, aux_sym_296, aux_sym_288, aux_eq_lem_3121, sym, aux_eq_lem_12187 h_step_54887, aux_sym_6445.aux_eq_lem_5043]

end AuxNs4304.AuxNs98.AuxNs962
