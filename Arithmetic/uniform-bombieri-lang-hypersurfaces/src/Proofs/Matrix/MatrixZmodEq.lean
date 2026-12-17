module
public import Proofs.NumberField.NumberFieldMatrixDet44
public import Proofs.Matrix.MatrixDetZmodLe6

@[expose] public section

namespace AuxNs3019

theorem eq_of_matrix_zmod_lem_46 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    matrixDetZmodDef_5 p g T = AuxNs6028.aux_decl_297 p g T :=
  rfl

theorem aux_lem_32085 : matrixZmodPrimeDef_15 := by
  intro p _ g T hT hT₀
  rw [eq_of_matrix_zmod_lem_46]
  exact AuxNs6028.aux_le_lem_6238 g hT hT₀

end AuxNs3019
