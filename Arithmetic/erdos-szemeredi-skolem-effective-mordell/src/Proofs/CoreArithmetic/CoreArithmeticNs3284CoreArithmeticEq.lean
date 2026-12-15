import Proofs.LinearRecurrence.PolynomialRingsNs260ComputableEq994
import Proofs.CoreArithmetic.ArtinGaloisNs1256CoreArithmeticEq
import Proofs.CoreArithmetic.EffectiveFormNext
import Proofs.LinearRecurrence.PolynomialRingsNs10MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolySupp
import Proofs.MatrixLinear.PolynomialRingsNs10LinIndepSubmodule
import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsLePart2
import Proofs.ArtinGalois.PolynomialRingsNs10MvpolyPolySuppPart2
import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolySuppPart3
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart5
import Proofs.ArtinGalois.PolynomialRingsNs10WittSubspaceMvpoly
import Proofs.MatrixLinear.PolynomialRingsNs10IdealsMatrixLinearMem
import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsEq
import Proofs.ArtinGalois.EffectiveFormCoeffNatDeg
import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsLe
import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyLe
import Proofs.PolynomialRings.PolynomialRingsNs10TotDegEq
import Proofs.CombinatoricsGraph.PolynomialRingsNs10CombinatoricsGraphLe
import Proofs.ArtinGalois.PolynomialRingsNs10MvpolyPolySupp
import Proofs.ArtinGalois.PolynomialRingsNs10BoundedMvpolyPolySupp
import Proofs.CombinatoricsGraph.PolynomialRingsNs10ArtinGalois3028
import Proofs.PolynomialRings.EffectiveFormMvpolyPolyProd
import Proofs.MatrixLinear.PolynomialRingsNs10ArtinGalois3028
import Proofs.ArtinGalois.PolynomialRingsNs10ArtinGaloisEq
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart4
import Proofs.PolynomialRings.EffectiveFormLawsWittSubspaceMvpoly
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpoly
import Proofs.MatrixLinear.EffectiveFormReductionTotDegLe
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart2
import Proofs.PolynomialRings.EffectiveFormCoeffLeMvpoly
import Proofs.PolynomialRings.EffectiveFormWittSubspaceMvpolyPart3
import Proofs.PolynomialRings.EffectiveFormPolynomialRings802

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs3284

open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_24628 (G G' : ℕ → ℕ) (h : CoreArithmeticNs78 3 G G') : PolynomialRingsNs10.CoreArithmeticNs134 G' :=
  deriv_eq_lem_582 PolynomialRingsNs10.linear_recurrence_le_lem_52 PolynomialRingsNs10.combinatorics_graph_le_lem_2680 PolynomialRingsNs10.coreArithmeticDef_452 PolynomialRingsNs10.polynomial_rings_eq_lem_3978 PolynomialRingsNs10.artin_galois_eq_lem_1146 PolynomialRingsNs10.polynomial_rings_eq_lem_408
    PolynomialRingsNs10.mvpoly_poly_eq_lem_562 PolynomialRingsNs10.matrix_linear_eq_lem_5098 PolynomialRingsNs10.matrix_linear_le_lem_1722 PolynomialRingsNs10.artin_galois_eq_lem_2010 PolynomialRingsNs10.artin_galois_eq_lem_9884 PolynomialRingsNs10.polynomial_rings_eq_lem_826 PolynomialRingsNs10.polynomial_rings_eq_lem_122
    PolynomialRingsNs10.polynomial_rings_eq_lem_2934 PolynomialRingsNs10.polynomial_rings_eq_lem_3592 PolynomialRingsNs10.matrix_linear_eq_lem_7442 PolynomialRingsNs10.polynomial_rings_le_lem_156 PolynomialRingsNs10.artin_galois_eq_lem_1552 PolynomialRingsNs10.mvpoly_poly_eq_lem_2412
    PolynomialRingsNs10.artin_galois_eq_lem_1926 PolynomialRingsNs10.combinatorics_graph_eq_lem_6310 G G' h

open Arithmetic2.ArtinGaloisNs1256 in
theorem core_arithmetic_eq_lem_14920 : PolynomialRingsNs54 := ArtinGaloisNs1256.core_arithmetic_eq_lem_14920 core_arithmetic_eq_lem_24628 PolynomialRingsNs10.artin_galois_eq_lem_1552 PolynomialRingsNs260.linear_recurrence_eq_lem_118

open Arithmetic2.CurveReduction.EffectiveForm in
theorem core_arithmetic_eq_lem_4258 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : CoreArithmeticNs3494 (jump (jump G)) IsArtinGaloisExistsPred468 := by
  have de := h.core_arithmetic_eq_lem_22326 0 fun _ k => poly_exists_lem polynomial_rings_eq_lem_7230 _ _ k
  have no := h.core_arithmetic_eq_lem_22326 0 fun _ k => mvpoly_poly_eq_lem_1490 _ _ k
  have matrix_det_deriv_eq_lem_18 := h.core_arithmetic_eq_lem_22326 0 fun _ k => mvpoly_poly_abs_eq_lem_44 _ _ k
  have tr := h.core_arithmetic_eq_lem_22326 1 fun _ k => polynomial_rings_eq_lem_2042 _ _ k (de.at h 1) (no.at h 1)
  have st := h.core_arithmetic_eq_lem_22326 1 fun _ k => polynomial_rings_eq_lem_6618 _ _ k (de.at h 1) (no.at h 1) (matrix_det_deriv_eq_lem_18.at h 1)
  exact h.jump.core_arithmetic_eq_lem_1572 fun _ k =>
    polynomial_rings_eq_lem_5746 abs_eq_lem_182 _ _ k ((tr.next h).at h.jump 0) ((st.next h).at h.jump 0)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs3284
