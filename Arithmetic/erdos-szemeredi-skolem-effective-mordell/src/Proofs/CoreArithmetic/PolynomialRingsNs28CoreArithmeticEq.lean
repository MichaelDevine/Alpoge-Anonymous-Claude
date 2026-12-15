module
public import Proofs.MatrixLinear.PolynomialRingsNs28MatrixLinear1270
public import Proofs.MatrixLinear.PolynomialRingsNs28SubmoduleStruct52
public import Proofs.MatrixLinear.CoreArithmeticNs3048MatrixLinearStruct198
public import Proofs.WittSubspace.PolynomialRingsNs28MvpolyPolyIdeal
public import Proofs.PolynomialRings.PolynomialRingsNs28MvpolyPolyCoeff
public import Proofs.PolynomialRings.PolynomialRingsNs28PolynomialRingsEq
public import Proofs.MatrixLinear.PolynomialRingsNs28IdealPrimeEq
public import Proofs.MatrixLinear.PolynomialRingsNs28MatrixLinearLe
public import Proofs.MatrixLinear.PolynomialRingsNs28MatrixLinearEqPart3
public import Proofs.ArtinGalois.PolynomialRingsNs28PolynomialRingsEq
public import Proofs.WittSubspace.PolynomialRingsNs28TwistMvpolyPoly434
public import Proofs.MatrixLinear.PolynomialRingsNs28MatrixLinearMem
public import Proofs.PolynomialRings.PolynomialRingsNs28PolynomialRingsFinite
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticEqPart2
public import Proofs.MatrixLinear.PolynomialRingsNs28Submodule284
public import Proofs.WittSubspace.PolynomialRingsNs28MvpolyPolySubmodule
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticEqPart3
public import Proofs.MatrixLinear.PolynomialRingsNs28Ideal10
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticMem
public import Proofs.PolynomialRings.PolynomialRingsNs28MvpolyPolyIdeal
public import Proofs.CoreArithmetic.PolynomialRingsNs28PolyIdealCoeff
public import Proofs.CoreArithmetic.PolynomialRingsNs28PrimeMem30
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticDvd
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticExists
public import Proofs.PolynomialRings.PolynomialRingsNs28MvpolyPoly1058
public import Proofs.PolynomialRings.PolynomialRingsNs28FractionsPolynomialRingsEq
public import Proofs.MatrixLinear.PolynomialRingsNs28MatrixLinearEqPart2
public import Proofs.MatrixLinear.PolynomialRingsNs28MatrixLinearEq

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

theorem core_arithmetic_eq_lem_20644 : IsCoreArithmeticEqPred1398 :=
  matrix_linear_prop_lem_1270 polynomial_rings_eq_lem_6404
    core_arithmetic_eq_lem_19614

theorem core_arithmetic_eq_lem_25542 : IdealStruct94 :=
  matrix_linear_prop_lem_436 poly_ideal_coeff_eq_lem
    matrix_linear_eq_lem_8340

theorem core_arithmetic_eq_lem_2378 : IdealPrimeStruct :=
  matrix_linear_prop_lem_2324 matrix_linear_eq_lem_13734
    matrix_linear_eq_lem_12958

theorem core_arithmetic_eq_lem_10800 : IdealSubmodulePrimeStruct :=
  matrix_linear_prop_lem_2260 core_arithmetic_eq_lem_2378 prime_mem_lem_30
    matrix_linear_eq_lem_1288

theorem core_arithmetic_eq_lem_7566 : IdealStruct60 :=
  matrix_linear_prop_lem_952 core_arithmetic_eq_lem_9170 inj_eq_lem_262

theorem core_arithmetic_eq_lem_21122 : IsIdealPrimeInjNePred :=
  matrix_linear_prop_lem_1672 polynomial_rings_eq_lem_6538 core_arithmetic_eq_lem_716
    polynomial_rings_eq_lem_6112 matrix_linear_eq_lem_3998

theorem core_arithmetic_eq_lem_24498 : SubmoduleStruct28 :=
  matrix_linear_prop_lem_1676 matrix_linear_eq_lem_5668
    matrix_linear_eq_lem_5292

theorem core_arithmetic_eq_lem_4128 : CoreArithmeticStruct70 :=
  fun D R _ _ _ _ _ => CoreArithmeticNs3048.matrix_linear_ne_zero_lem_640 D R

theorem core_arithmetic_eq_lem_5922 : CoreArithmeticStruct412 :=
  fun D _ _ _ _ _ _ _ hg => CoreArithmeticNs3048.MatrixLinearStruct198 (A := D) hg

theorem core_arithmetic_eq_lem_10250 : CoreArithmeticStruct114 :=
  fun D _ _ _ _ _ _ _ h => CoreArithmeticNs3048.MatrixLinearStruct366 (A := D) h

theorem core_arithmetic_eq_lem_13842 : IsIdealExistsPred46 :=
  matrix_linear_prop_lem_878 core_arithmetic_eq_lem_4128 core_arithmetic_eq_lem_5922 core_arithmetic_eq_lem_10250
    core_arithmetic_eq_lem_24778

theorem core_arithmetic_eq_lem_2080 : IsIdealExistsPred68 :=
  matrix_linear_prop_lem_1402 core_arithmetic_eq_lem_13842 core_arithmetic_eq_lem_7566

theorem matrix_eq_lem_2376 : MvpolyPolyIdealStruct144 :=
  witt_subspace_eq_lem_2786 core_arithmetic_eq_lem_20644
    (mvpoly_poly_eq_lem_248 core_arithmetic_eq_lem_20644 submodule_eq_lem_224)

theorem core_arithmetic_prop_of_matrix_lem_150 (g M : ℕ) (ε : Type) [Finite ε] (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (h_prime_spectrum_hyp_2 : ε → ℕ) (hA : IsAnalyticMatrixEqPred g M E h_prime_spectrum_hyp_2) : MvpolyPolyIdealStruct114 g M :=
  witt_subspace_prop_of_matrix_lem_8 polynomial_rings_eq_lem_6844 polynomial_rings_eq_lem_2358 matrix_eq_lem_2376 g M ε
    E h_prime_spectrum_hyp_2 hA

theorem matrix_linear_eq_lem_1452 (h : IsMvpolyPolyCoeffExistsPred42) : Arithmetic2.AbelianHeights.IsAbelianHeightsExistsPred128 :=
  artin_galois_eq_lem_1410 h

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
