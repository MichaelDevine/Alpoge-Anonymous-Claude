module

public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixMatrix88
public import Proofs.MatrixLinear.CoreArithmeticNs822BlockSumIff

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

open Matrix

theorem matrix_det_prop_lem {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ MatrixLinearNs1880 (matrixMatrixDef_88 U Y) :=
  MatrixLinearNs1754.CoreArithmeticNs822.abs_eq_lem_272 g Y hY

end Arithmetic2.PolynomialRingsNs260
