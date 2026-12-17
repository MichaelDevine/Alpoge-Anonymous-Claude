module

public import Proofs.Matrix.MatrixFinsetCard2
public import Proofs.Matrix.MatrixDetRingHom4

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxStruct51

open Matrix

theorem matrix_det_exists_lem_2 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ AuxNs4699 (matrixDef_81 U Y) :=
  AuxNs4386.AuxNs1531.aux_lem_5291 g Y hY

end aux_sym_5167.AuxStruct51
