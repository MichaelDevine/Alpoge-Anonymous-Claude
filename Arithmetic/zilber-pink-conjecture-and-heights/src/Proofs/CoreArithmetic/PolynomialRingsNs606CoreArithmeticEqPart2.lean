import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs606NormNeZero
import Proofs.CoreArithmetic.MatrixLinearNs322MatrixEq1324

set_option autoImplicit false

namespace PureShimura.PolynomialRingsNs606

theorem core_arithmetic_eq_lem_10032 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540) (re : IsArtinGaloisExistsPred504) (bs : MatrixLinearNs806.IsAbsExistsPred92) (S : WittSubspaceNs1120) : IsMatrixLinearEqPred1750 S :=
  artin_galois_eq_lem_5512 S artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 (MatrixLinearNs322.core_arithmetic_eq_lem_13896 re bs)

end PureShimura.PolynomialRingsNs606
