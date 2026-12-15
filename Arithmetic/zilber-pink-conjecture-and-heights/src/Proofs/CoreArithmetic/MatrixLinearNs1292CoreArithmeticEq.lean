import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix
variable {F : Sc}
theorem core_arithmetic_eq_lem_19300 (h : IsMatrixLinearExistsPred12 F) : IsMatrixExistsPred58 F := h.1
theorem matrix_linear_iff_lem_120 (h : IsNcardAbsLePred14 F) : matrixMatrixDef_282 F := h.1
theorem core_arithmetic_eq_lem_20744 (h : IsMatrixLinearExistsPred12 F) (D : PolynomialRingsNs280) (R : ℕ) (s : ArtinGaloisNs818 D R) (m : W.IsPolynomialRingsNeZeroPred D) (c : ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) : PolynomialRingsNs1402.CoreArithmeticNs1474 D (F R) :=
  h.2 D R s m c
end PureShimuraBounds.MatrixLinearNs1292
