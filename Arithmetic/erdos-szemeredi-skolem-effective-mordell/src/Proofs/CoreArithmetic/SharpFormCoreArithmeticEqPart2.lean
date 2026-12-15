import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart9
import Proofs.CoreArithmetic.PolynomialRingsNs74CoreArithmetic2250
import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsEq
import Proofs.PolynomialRings.SharpFormPolynomialRingsLePart4
import Proofs.PolynomialRings.SharpFormDerivEqZero
import Proofs.PolynomialRings.SharpFormPointPolyDerivEq
import Proofs.PolynomialRings.SharpFormPolynomialRingsEqPart3
import Proofs.PolynomialRings.SharpFormMvpolyPolyEq
import Proofs.AbelianHeights.SharpFormExpLeFinrank
import Proofs.AbelianHeights.SharpFormSumEqMvpoly
import Proofs.WittSubspace.WittSubspaceNs1062MatrixLinearEq
import Proofs.PolynomialRings.SharpFormPolynomialRingsEqPart4
import Proofs.WittSubspace.SharpFormWittSubspaceEq
import Proofs.PolynomialRings.SharpFormSystemMatrixEq14
import Proofs.AbelianHeights.SharpFormPolynomialRingsMvpolyPart2

namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs2322

theorem core_arithmetic_eq_lem_19938 (a : ℕ) : FinrankSumStruct4 a (coreArithmeticDef_1626 a)^[9 ^ 5] :=
  have rank := PolynomialRingsNs86.matrix_linear_eq_lem_12290
    (PolynomialRingsNs86.polynomial_rings_eq_lem_7446 PolynomialRingsNs86.matrix_linear_eq_lem_1614 PolynomialRingsNs86.abelianHeightsDef_650)
  have absDef_402 := core_arithmetic_eq_lem_9750 a _ _ (core_arithmetic_eq_lem_17012 (i := 0) (j := 4) core_arithmetic_eq_lem_16344)
  polynomial_rings_le_lem_1018 core_arithmetic_eq_lem_16344 (PolynomialRingsNs86.polynomial_rings_eq_lem_4544 rank) (PolynomialRingsNs74.PolynomialRingsNs86.core_arithmetic_eq_lem_16750 rank) a _ _
    (core_arithmetic_eq_lem_17012 (i := 4) (j := 5) core_arithmetic_eq_lem_16344)
    (core_arithmetic_eq_lem_22202 (MatrixLinearNs2526.matrix_linear_eq_lem_4424 MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.core_arithmetic_ne_zero_lem_464 MatrixLinearNs2526.matrix_linear_eq_lem_6808
      MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32) MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.artin_galois_eq_lem_1400 a _ _ (core_arithmetic_eq_lem_17012 (i := 1) core_arithmetic_eq_lem_16344)
      (matrix_linear_eq_lem_2622 PolynomialRingsNs86.matrix_linear_eq_lem_1614 PolynomialRingsNs10.mvpoly_poly_eq_lem_2412 a _ _ (core_arithmetic_eq_lem_17012 (i := 0) core_arithmetic_eq_lem_16344)))
    absDef_402.1 absDef_402.2

theorem core_arithmetic_eq_lem_234 : MvpolyPolyFinrankStruct :=
  have parameters := polynomial_rings_le_lem_284 core_arithmetic_eq_lem_14920.reg
  abelian_heights_eq_lem_1688 core_arithmetic_eq_lem_16344 core_arithmetic_eq_lem_14920.reg (deriv_sum_ne_zero_lem_2 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.extension core_arithmetic_eq_lem_14920.above)
    (polynomial_rings_le_lem_878 core_arithmetic_eq_lem_16344 (core_arithmetic_eq_lem_5068 (CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344)) core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.dependent parameters)
    (polynomial_rings_eq_lem_3384 PolynomialRingsNs74.polynomial_rings_eq_lem_3750 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.linear parameters) polynomial_rings_eq_lem_320 core_arithmetic_eq_lem_19938
    (polynomial_rings_eq_lem_7416 abelian_heights_le_lem_282 finrank_le_lem_252 coreArithmeticDef_998) witt_subspace_eq_lem_2980

end Arithmetic2.V.SharpForm
