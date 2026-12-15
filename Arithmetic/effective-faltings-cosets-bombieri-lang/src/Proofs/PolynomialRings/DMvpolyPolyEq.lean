import Proofs.WittSubspace.DMvpolyPolyDiscr
import Proofs.MatrixLinear.DMatrixCoeffEq

namespace Arithmetic2.D
open Polynomial

theorem mvpoly_poly_eq_lem_534 : MvpolyPolyStruct186 := by
  intro R S _ _ φ G H hG
  exact matrix_linear_eq_lem_9520 (MvPolynomial.map φ) hG H

end Arithmetic2.D
