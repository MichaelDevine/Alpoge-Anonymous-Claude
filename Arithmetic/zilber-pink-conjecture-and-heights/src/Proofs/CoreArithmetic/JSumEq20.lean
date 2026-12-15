import Proofs.CoreArithmetic.CoreArithmeticNs3820MatrixLinearExists
import Proofs.CoreArithmetic.JSumEq20Part2
import Proofs.CoreArithmetic.CoreArithmeticNs186PolyIdealPrime
import Proofs.CoreArithmetic.UTensorPower
import Proofs.MatrixLinear.BCoreArithmetic1216
import Proofs.CombinatoricsGraph.ArtinGaloisNs1354LogHeightEq
import Proofs.PolynomialRings.ArtinGaloisNs2232PolynomialRingsMvpoly
import Proofs.CoreArithmetic.ArtinGaloisNs2232LeSubmodule8
import Proofs.MatrixLinear.ArtinGaloisNs2232MatrixLinearEventually
import Proofs.CoreArithmetic.BCoreArithmeticEqPart12
import Proofs.MatrixLinear.BInjEq564
import Proofs.PolynomialRings.PolynomialRingsNs1468MvpolyPolyExists
import Proofs.MatrixLinear.MatrixLinearNs1112MatrixLinear1224
import Proofs.MatrixLinear.ArtinGaloisNs2390ArtinGaloisExists
import Proofs.MatrixLinear.ArtinGaloisNs2390SubmoduleLe46
import Proofs.MatrixLinear.MatrixLinearNs2794AbelianHeightsLe
import Proofs.ArtinGalois.PConvexMeasureNs860
import Proofs.ArtinGalois.CoreArithmeticNs870CoeffTotDeg

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3820
theorem sum_eq_lem_20 : PolynomialRingsNs954 := PolynomialRingsNs1468.polynomial_rings_exists_lem_382 core_arithmetic_eq_lem_3384.G CoreArithmeticNs1418.abs_exists_lem ArtinGaloisNs298.K.tac_step_4 (CoreArithmeticNs2720.core_arithmetic_eq_lem_15466 ⟨⟩) MatrixLinearNs2372.CurveReduction.ArtinGaloisNs678.core_arithmetic_eq_lem_192
theorem core_arithmetic_eq_lem_21960 (t : IsPolynomialRingsDvdPred) : IsProdDvdPred := B.core_arithmetic_eq_lem_4404 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_20220 ⟨⟩) (core_arithmetic_eq_lem_5860 ⟨⟩) (B.core_arithmetic_eq_lem_17920 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 ⟨⟩)) t
theorem val_le_of_submodule_lem_8 : IsPolynomialRingsDvdPred4 := ArtinGaloisNs2232.val_le_of_submodule_lem_8 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 ⟨⟩) (core_arithmetic_eq_lem_4648 ⟨⟩) (core_arithmetic_eq_lem_10764 ⟨⟩)
theorem core_arithmetic_eq_lem_21204 : IsMonoCardLePred := ArtinGaloisNs2390.core_arithmetic_eq_lem_21204 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_5534 ⟨⟩)
theorem matrix_deriv_eq_lem_10 : IsComplexAnalyticMemPred4 := ArtinGaloisNs2390.matrix_deriv_eq_lem_10 core_arithmetic_eq_lem_3384 (core_arithmetic_eq_lem_20220 ⟨⟩) (core_arithmetic_eq_lem_5860 ⟨⟩) (core_arithmetic_eq_lem_19612 ⟨⟩)
theorem primeDef_258 : IsMatrixLinearLtPred70 := IsArtinGaloisLtPred2 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_8658 ⟨⟩) (core_arithmetic_eq_lem_910 ⟨⟩) (core_arithmetic_eq_lem_21736 ⟨⟩) (core_arithmetic_eq_lem_10918 ⟨⟩) (core_arithmetic_eq_lem_5534 ⟨⟩) (core_arithmetic_eq_lem_14722 ⟨⟩)
theorem IsConvexMeasureExistsPred2 : ArtinGaloisNs26 := P.IsConvexMeasureExistsPred2 core_arithmetic_eq_lem_3384.G core_arithmetic_eq_lem_3384.k core_arithmetic_eq_lem_3384.h0 ArtinGaloisNs298.K.tac_step_4 ArtinGaloisNs298.K.prime_spectrum_ideal_norm_ideal_le_lem_2 (CoreArithmeticNs870.artin_galois_eq_lem_8274 PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 PureShimuraBounds.K.CoreArithmeticNs186.polyIdealPrimeDef PureShimuraBounds.K.CoreArithmeticNs186.polynomialRingsDef_528)
theorem polynomial_rings_eq_lem_5784 : IsWittSubspaceEqPred1366 := P.polynomial_rings_eq_lem_5784 core_arithmetic_eq_lem_3384.G core_arithmetic_eq_lem_3384.h0
theorem core_arithmetic_eq_lem_42 : PureShimuraBounds.B.IsMatrixLinearExistsPred190 := PureShimuraBounds.B.core_arithmetic_eq_lem_42 CoreArithmeticNs2352.combinatorics_graph_eq_lem_462 PureShimuraBounds.B.ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16 (PureShimuraBounds.B.ArtinGaloisNs1354.artin_galois_eq_lem_5126 PureShimuraBounds.B.ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16)
theorem core_arithmetic_prop_lem_1362 (t : IsPolynomialRingsDvdPred) (s : IsMatrixLinearEventuallyPred20) (d : IsMonoExistsPred2) (h : ∃ S, IsPolynomialRingsEqPred S) : IsArtinGaloisExistsPred176 := h.elim fun S e =>
  ArtinGaloisNs2232.matrix_linear_eq_lem_8636 core_arithmetic_eq_lem_4802.base (core_arithmetic_eq_lem_8658 ⟨⟩) (core_arithmetic_eq_lem_910 ⟨⟩) val_le_of_submodule_lem_8 core_arithmetic_eq_lem_21204 matrix_deriv_eq_lem_10 s primeDef_258 d S (ArtinGaloisNs2232.polynomial_rings_prop_lem_2000 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_20220 ⟨⟩) (core_arithmetic_eq_lem_5860 ⟨⟩) (core_arithmetic_eq_lem_11936 ⟨⟩) CoreArithmeticNs1418.abs_exists_lem
    (CoreArithmeticNs2720.core_arithmetic_eq_lem_15466 ⟨⟩) PureShimuraBounds.U.tensorPower t val_le_of_submodule_lem_8 (core_arithmetic_eq_lem_21960 t) sum_eq_lem_20 S (core_arithmetic_eq_lem_25750 ⟨⟩ S e))
theorem core_arithmetic_prop_lem_176 (s : IsMatrixLinearEventuallyPred20) (F : ℕ → ℕ) (g : PureShimuraBounds.PolynomialRingsNs712 F) (l : ∀ R, PureShimuraBounds.ContainsSpecialLinear R → F R ≤ ack 11 R) :
    IsCardSumExistsPred10 F → IsPolynomialRingsExistsPred364 F → IsComplexAnalyticLePred8 F → IsCoreArithmeticEqPred2584 F → IsCoreArithmeticEqPred1296 F → IsMatrixLinearEqZeroPred18 :=
  MatrixLinearNs2794.matrix_linear_eq_lem_4992 core_arithmetic_eq_lem_3384 ArtinGaloisNs298.J.core_arithmetic_le_lem_4776 ArtinGaloisNs298.J.linear_recurrence_iff_lem_14.alg CoreArithmeticNs2352.combinatorics_graph_eq_lem_462 PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 core_arithmetic_eq_lem_21204 s primeDef_258 core_arithmetic_eq_lem_42 (ArtinGaloisNs298.J.core_arithmetic_eq_lem_14870 ArtinGaloisNs298.J.IsCombinatoricsGraphLtPred14 ArtinGaloisNs298.J.sum_eq_lem_20) F g l
end MixedShimuraBounds.J
