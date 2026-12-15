import Proofs.PolynomialRings.PolynomialRingsNs1080Lift
import Proofs.TensorLiouville.CoreArithmeticNs286AbsIff196
import Proofs.TensorLiouville.TensorLiouvilleNs130PolynomialRingsLe
import Proofs.CombinatoricsGraph.MatrixLinearNs1510MatrixLinearMatrix
import Proofs.PolynomialRings.TensorLiouvilleNs134CoreArithmeticExists
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.PolynomialRings.MatrixLinearNs2644MvpolyPolyCoeff
import Proofs.ArtinGalois.ArtinGaloisNs2210ProdMemSubmodule
import Proofs.ArtinGalois.ArtinGaloisNs2210FinrankCardExists
import Proofs.MatrixLinear.PMono
import Proofs.MatrixLinear.MatrixLinearNs2648MvpolyPolySubmodule
import Proofs.PolynomialRings.MatrixLinearNs1586MvpolyPolySubmodule

set_option autoImplicit false
namespace PureShimuraBounds.K.CoreArithmeticNs186
theorem core_arithmetic_le_lem_4588 : PolynomialRingsNs1080.PolynomialRingsNs756 fun x y : ℝ => x ≤ y := ⟨fun _ => le_antisymm_iff, fun _ _ _ o => mul_le_mul_iff_left₀ (by positivity)⟩
theorem norm_le_lem_130 : IsNormAbsNeZeroPred := MatrixLinearNs2644.norm_le_lem_130
theorem artin_galois_ne_zero_of_mvpoly_poly_lem_36 : IsPolynomialRingsEqPred330 := MatrixLinearNs2644.artin_galois_ne_zero_of_mvpoly_poly_lem_36
theorem polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2 := ArtinGaloisNs2210.artin_galois_le_lem_292 norm_le_lem_130
theorem affineHeight : FinrankCardStruct := ArtinGaloisNs2210.abs_eq_zero_lem_46 norm_le_lem_130
theorem core_arithmetic_eq_lem_4304 : CardStruct10 := ArtinGaloisNs2210.artin_galois_le_lem_2286 norm_le_lem_130
theorem core_arithmetic_eq_lem_8224 : IsPolynomialRingsEqPred1502 := PolynomialRingsNs1080.core_arithmetic_eq_lem_8224
theorem core_arithmetic_eq_lem_4836 : IsPolynomialRingsEqPred648 := PolynomialRingsNs1080.artin_galois_le_lem_1664 (T := IsArtinGaloisLePred46) (fun _ => core_arithmetic_le_lem_4588) fun _ _ => CoreArithmeticNs286.matrix_linear_prop_of_matrix_lem
theorem val_ne_lem_12 : IsPolynomialRingsEqPred970 := MatrixLinearNs1510.val_ne_lem_12
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (K : Type) [Field K] : IsMvpolyPolyDerivIffPred2 K := P.matrix_linear_eq_of_mvpoly_poly_lem_274 K
theorem artin_galois_eq_lem_6632 : CoreArithmeticNs2176 := P.artin_galois_eq_lem_6632
theorem polynomial_rings_eq_lem_1386 : IsPolynomialRingsEqPred660 := PolynomialRingsNs1080.polynomial_rings_eq_lem_1386
theorem core_arithmetic_eq_lem_9448 : IsPolynomialRingsEqPred908 := PolynomialRingsNs1080.polynomial_rings_le_lem_1462 (T := IsArtinGaloisLePred46) (fun _ => core_arithmetic_le_lem_4588) (fun _ _ => CoreArithmeticNs286.matrix_linear_prop_of_matrix_lem) fun _ => PolynomialRingsNs1080.combinatorics_graph_le_lem_2652
theorem convex_measure_eq_lem_4730 : IsPolynomialRingsFrequentlyPred := CoreArithmeticNs286.convex_measure_eq_lem_4730
theorem val_lt_lem_294 : PolynomialRingsStruct452 := TensorLiouvilleNs130.val_lt_lem_294 core_arithmetic_eq_lem_4836 core_arithmetic_eq_lem_9448 artin_galois_ne_zero_of_mvpoly_poly_lem_36 norm_le_lem_130
theorem matrix_linear_ne_zero_lem_16 : PolynomialRingsNs1990 := TensorLiouvilleNs134.matrix_linear_ne_zero_lem_16 norm_le_lem_130
theorem matrix_linear_lt_lem_10 : MatrixLinearNs1474 := TensorLiouvilleNs134.matrix_linear_lt_lem_10 norm_le_lem_130
theorem matrix_det_exists_of_lin_indep_lem_2 : SubmoduleCardAbsStruct6 := P.matrix_det_exists_of_lin_indep_lem_2 polynomial_rings_eq_lem_1386 artin_galois_ne_zero_of_mvpoly_poly_lem_36
theorem core_arithmetic_eq_lem_19180 : IsMvpolyPolySubmoduleExistsPred20 := MatrixLinearNs2648.core_arithmetic_eq_lem_19180
theorem norm : IsMatrixLinearIffPred134 := MatrixLinearNs1586.norm
end PureShimuraBounds.K.CoreArithmeticNs186
