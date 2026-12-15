import Proofs.CoreArithmetic.CMFieldPropertiesMatrix616

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties
open PlacedTensorLiouville Arithmetic2.AllDegreesForm

namespace WittSubspaceNs898
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_eq_lem_398 (dep : ι → ℕ) (y : ι → WittSubspaceNs46 p) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) :
    Matrix.of (G.matrix_linear_exists_lem dep y w) = matrixDef_616 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.matrix_linear_exists_lem, matrixDef_616, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem matrix_lt_lem_70 (dep : ι → ℕ) (y : ι → WittSubspaceNs46 p) : matrixDef_616 dep y * matrixDef_616 dep (-y) = 1 := by
  refine (matrix_eq_lem_398 dep y (matrixDef_616 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.matrix_linear_exists_lem, matrixDef_616, Matrix.one_apply, Pi.single_apply, eq_comm]

end WittSubspaceNs898

theorem witt_subspace_eq_lem_694 : WittSubspaceNs898 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, WittSubspaceNs898.matrix_eq_lem_398 dep y w⟩
  set N := (matrixDef_616 dep y).map (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) with hN
  have hinv : N * (matrixDef_616 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, WittSubspaceNs898.matrix_lt_lem_70, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end Arithmetic2.AllDegreesForm.CMFieldProperties
