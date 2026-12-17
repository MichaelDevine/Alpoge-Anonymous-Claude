import Proofs.Matrix.MatrixZmodPrime11

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238
open aux_sym_4249 aux_sym_5167.aux_sym_10058

namespace AuxNs5194
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_eq_lem_51 (dep : ι → ℕ) (y : ι → AuxNs265 p) (w : G.AuxStruct196 dep → A → AuxNs265 p) :
    Matrix.of (G.aux_sym_53 dep y w) = matrixDef_230 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.aux_sym_53, matrixDef_230, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem aux_eq_lem_5219 (dep : ι → ℕ) (y : ι → AuxNs265 p) : matrixDef_230 dep y * matrixDef_230 dep (-y) = 1 := by
  refine (matrix_eq_lem_51 dep y (matrixDef_230 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.aux_sym_53, matrixDef_230, Matrix.one_apply, Pi.single_apply, eq_comm]

end AuxNs5194

theorem aux_decl_564 : AuxNs5194 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, AuxNs5194.matrix_eq_lem_51 dep y w⟩
  set N := (matrixDef_230 dep y).map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) with hN
  have hinv : N * (matrixDef_230 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, AuxNs5194.aux_eq_lem_5219, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end aux_sym_5167.aux_sym_10058.aux_sym_8238
