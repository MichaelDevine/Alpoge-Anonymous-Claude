import Proofs.CoreArithmetic.JCoreArithmeticEqPart9
import Proofs.CoreArithmetic.JArtinGalois310
import Proofs.MatrixLinear.QMatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs2216PolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs854MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1652ArtinGaloisNe
import Proofs.PolynomialRings.ArtinGaloisNs2632PolynomialRingsExists
import Proofs.MatrixLinear.PolynomialRingsNs1638ArtinGaloisLe
import Proofs.CoreArithmetic.QCoreArithmeticExistsPart2

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3820 MixedShimuraBounds.Q
open PureShimuraBounds.K.CoreArithmeticNs186 ArtinGaloisNs298.J
theorem core_arithmetic_eq_lem_22760 : MatrixLinearNs718 6 (1 + 2) IsMatrixLinearExistsPred556 := matrix_linear_le_lem_32 (X := IsCardSumExistsPred10) (fun F g em n D μ₀ h R N b s MatrixLinearNs996 l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := CoreArithmeticNs2366.val_le_lem_22 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 norm_le_lem_130 core_arithmetic_eq_lem_20046.good F g n D μ₀ h γ r B 𝔲 e _ N s1 MatrixLinearNs996 (l.trans (core_arithmetic_le_lem_4074 g R).le)
  have u : F (F R) ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 F R := core_arithmetic_le_lem_5572 (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', MatrixLinearNs394.polynomial_rings_eq_lem_2330 s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) IsCoreArithmeticEqPred10
theorem witt_subspace_lt_lem_190 {S : WittSubspaceNs1120} (x : CoreArithmeticStruct404 S) : Heights := by
  have hx := tendstoDef_18 (MatrixLinearNs854.deriv_sum_eq_of_mvpoly_poly_lem core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_8224 polyIdealPrimeDef norm_le_lem_130 polynomialRingsDef_528 core_arithmetic_eq_lem_23888) (up (polynomialRingsDef_452 x) 19 930) (artin_galois_prop_lem_310 x).1
  have IsMvpolyPolyCoeffNeZeroPred := matrix_linear_le_lem_32 (X := (MvpolyPolyStruct20 · S)) (Y := (MvpolyPolyAnalyticStruct4 · S)) (fun F g p => ArtinGaloisNs2632.linear_recurrence_le_lem core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_10918 ⟨⟩) norm_integral_eq_of_measurable_lem (CoreArithmeticNs432.core_arithmetic_eq_lem_16702 ⟨⟩) computable_eq_lem_10
    (ArtinGaloisNs78.IsConvexMeasureIffPred PureShimuraBounds.B.ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16) F S g p.nm) (polynomialRingsDef_452 x)
  have sz : MatrixLinearNs718 6 1 IsSubmoduleAbsLePred2 := fun _ g _ => PolynomialRingsNs1638.matrix_linear_prop_lem_1622 core_arithmetic_eq_lem_3384 (core_arithmetic_eq_lem_5860 ⟨⟩) (core_arithmetic_eq_lem_19612 ⟨⟩) norm_le_lem_130 PureShimuraBounds.B.ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16 PureShimura.MatrixLinearNs806.MatrixLinearNs1450.matrix_linear_eq_lem_5978 g
  have g := PureShimuraBounds.J.core_arithmetic_le_lem_5724 (m := 19) (by decide)
  obtain ⟨p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := matrix_linear_eq_lem_6810 (up (polynomialRingsDef_452 x) 19 940) (matrix_linear_eq_lem_6810 (up core_arithmetic_eq_lem_22760 19 940) (matrix_linear_eq_lem_6810 (up combinatorics_graph_eq_lem_20 19 940) (matrix_linear_eq_lem_6810 (up (artin_galois_prop_lem_310 x).2 19 940)
    (matrix_linear_eq_lem_6810 (up hx 19 940) (matrix_linear_eq_lem_6810 (up IsMvpolyPolyCoeffNeZeroPred 19 940) (up sz 19 940)))))) _ g le_rfl
  exact matrix_linear_prop_lem_2032 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_5534 ⟨⟩) (core_arithmetic_eq_lem_5860 ⟨⟩) (core_arithmetic_eq_lem_19612 ⟨⟩) PolynomialRingsNs2216.submoduleDef_248 (CoreArithmeticNs1652.opt core_arithmetic_eq_lem_3384 (core_arithmetic_eq_lem_18998 ⟨⟩) core_arithmetic_eq_lem_4802.base
    (core_arithmetic_eq_lem_5860 ⟨⟩) (core_arithmetic_eq_lem_8658 ⟨⟩) (core_arithmetic_eq_lem_19612 ⟨⟩) (core_arithmetic_eq_lem_14128 ⟨⟩) (core_arithmetic_eq_lem_10918 ⟨⟩) (core_arithmetic_eq_lem_5534 ⟨⟩) (core_arithmetic_eq_lem_910 ⟨⟩) (core_arithmetic_eq_lem_698 ⟨⟩) (core_arithmetic_eq_lem_21736 ⟨⟩) (core_arithmetic_eq_lem_14722 ⟨⟩) (core_arithmetic_eq_lem_5258 ⟨⟩) (core_arithmetic_eq_lem_10764 ⟨⟩) (core_arithmetic_eq_lem_4648 ⟨⟩)) core_arithmetic_eq_lem_23888 matrix_deriv_eq_lem_10 p.matrixLinearDef_1292.toPolynomialRingsNs712
    (fun R r => (PureShimuraBounds.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902
theorem matrixDef_584 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) : Heights := (PureShimuraBounds.artin_galois_exists_lem_848 (CoreArithmeticNs2164.core_arithmetic_eq_lem_1306 ⟨h⟩)).elim fun S n => witt_subspace_lt_lem_190 (core_arithmetic_eq_lem_12170 ⟨h⟩ S n)
end MixedShimuraBounds.J
