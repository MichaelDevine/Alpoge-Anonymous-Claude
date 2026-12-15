module
public import Proofs.CoreArithmetic.CoreArithmeticNs406CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2110CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2110CoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2110SumLeCard
public import Proofs.CoreArithmetic.CoreArithmeticNs2110CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2110Cases
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardLe8
public import Proofs.CoreArithmetic.CoreArithmeticNs2110AbsNeZero
public import Proofs.CoreArithmetic.CoreArithmeticNs2110CoreArithmeticLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs2110AbsNeZeroPart2
public import Proofs.TorusFourier.AbelianHeightsNs338Torus4
public import Proofs.CoreArithmetic.AbelianHeightsNs338CardSum4
public import Proofs.TorusFourier.AbelianHeightsNs338TorusFourierCont
public import Proofs.CoreArithmetic.AbelianHeightsNs338MvpolyPolyCoeff
public import Proofs.TorusFourier.AbelianHeightsNs338CardLe348
public import Proofs.CombinatoricsGraph.CoreArithmeticNs406CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs406CoreArithmeticLe
public import Proofs.PolynomialRings.PolynomialRingsNs2332PolynomialRings548
public import Proofs.CombinatoricsGraph.PairCombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.PolynomialRingsNs2332AbsLePred14
public import Proofs.CombinatoricsGraph.PolynomialRingsNs2332CombinatoricsGraphNe
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLt
public import Proofs.AbelianHeights.ConvexMeasureNs20LogHeightFinrank
public import Proofs.WittSubspace.Frames2InfPlaceLog
public import Proofs.MatrixLinear.PolynomialRingsNs2332MvpolyPolyDeriv
public import Proofs.WittSubspace.PolynomialRingsNs2332TangentWittSubspace960
public import Proofs.PolynomialRings.PolynomialRingsNs2332NatDegLe
public import Proofs.PolynomialRings.PolynomialRingsNs2332MvpolyPoly26
public import Proofs.CoreArithmetic.ConvexMeasureNs20AbsLe1386
public import Proofs.PolynomialRings.ConvexMeasureNs20MvpolyPolyIdeal
public import Proofs.PolynomialRings.ConvexMeasureNs20MvpolyPolyMvpoly
public import Proofs.AbelianHeights.PolynomialRingsNs2332MvpolyPolyEq
public import Proofs.CoreArithmetic.PolynomialRingsNs2332MatrixLinearLe
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLe
public import Proofs.ConvexMeasure.TorusFourierNs14LogEq198
public import Proofs.CombinatoricsGraph.TorusFourierNs14CombinatoricsGraphEq
public import Proofs.TorusFourier.TorusFourierNs14FourierIntegralEq
public import Proofs.TorusFourier.TorusFourierNs14ContEq246
public import Proofs.TorusFourier.TorusFourierNs14FourierEqTorus
public import Proofs.CombinatoricsGraph.TorusFourierNs14CardEq670
public import Proofs.CoreArithmetic.TorusFourierNs14LogLe106
public import Proofs.CoreArithmetic.TorusFourierNs14CoreArithmeticLe
public import Proofs.TorusFourier.TorusFourierNs14FourierMeasurableEq
public import Proofs.CoreArithmetic.TorusFourierNs14WittSubspaceLe
public import Proofs.CombinatoricsGraph.TorusFourierNs14MvpolyPolyCoeff
public import Proofs.CoreArithmetic.TorusFourierNs14AbsLe2106
public import Proofs.CombinatoricsGraph.TorusFourierNs28CombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1046CombinatoricsGraph1068
public import Proofs.PolynomialRings.CombinatoricsGraphNs1046PolynomialRingsLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1046PolynomialRingsLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1046CardLePoly

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.MatrixLinearNs38
open Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110 Arithmetic2.TorusFourierNs28.AbelianHeightsNs338 Arithmetic2.TorusFourierNs28.CoreArithmeticNs406

theorem core_arithmetic_eq_lem_3166 (C : ℝ → ℝ) (hP : IsNcardAbsNeZeroPred C) :
    IsCoreArithmeticLePred404 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  core_arithmetic_eq_lem_12906 core_arithmetic_eq_lem_2800 (core_arithmetic_le_lem_38 matrix_det_eq_lem_316 core_arithmetic_eq_lem_2800) cases (core_arithmetic_eq_lem_2164 matrix_det_eq_lem_316 core_arithmetic_eq_lem_144 abs_eq_zero_lem_58)
    (core_arithmetic_eq_lem_8460 matrix_det_eq_lem_316 core_arithmetic_eq_lem_144 abs_eq_zero_lem_58 core_arithmetic_eq_lem_2800) (core_arithmetic_le_lem_2604 matrix_det_eq_lem_316 core_arithmetic_eq_lem_144 abs_eq_zero_lem_58) C hP

theorem core_arithmetic_eq_lem_1142 (C : ℝ → ℝ) (hP : IsNcardAbsNeZeroPred C) :
    IsNormIntegralLePred2 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  torus_fourier_lt_lem_2 norm_integral_le_lem card_sum_le_lem_126 torus_fourier_eq_lem_44 _ (core_arithmetic_eq_lem_21640 _ (core_arithmetic_eq_lem_3166 C hP))
    (core_arithmetic_eq_lem_3166 C hP)

theorem core_arithmetic_eq_lem_9570 (K : ℕ → ℕ) (hK : IsCardAbsExistsPred14 K) :
    IsNormSumLePred fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  core_arithmetic_eq_lem_7132 _ (core_arithmetic_eq_lem_3166 _ (combinatorics_graph_le_lem_1338 K hK))

theorem core_arithmetic_prop_lem_3112 (G G' : ℕ → ℕ) (lift : Arithmetic2.V.EffectiveForm.Lift G G') (fibre : Corollaries.CoreArithmeticNs1128.IsWittSubspaceEqPred96 G)
    (polynomial_rings_mem_of_has_deriv_deriv_lem : Arithmetic2.TorusFourierNs28.ConvexMeasureNs20.PolynomialRingsNs1882 G) : Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.IsCardAbsLePred16 G' :=
  Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.polynomial_rings_prop_lem_1826 Arithmetic2.TorusFourierNs28.Pair.combinatorics_graph_eq_lem_974 Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.combinatorics_graph_eq_lem_6126
    Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.combinatorics_graph_lt_lem_674 Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.core_arithmetic_lt_lem_184
    (Arithmetic2.TorusFourierNs28.ConvexMeasureNs20.abelian_heights_eq_lem_1694 Arithmetic2.TorusFourierNs28.Frames2.witt_subspace_eq_lem_2282) Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.matrix_linear_ne_zero_lem_458
    Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.witt_subspace_eq_lem_1520 Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.poly_exists_lem_26
    (Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.polynomial_rings_eq_lem_212 Arithmetic2.TorusFourierNs28.ConvexMeasureNs20.ideal_le_lem_90 Arithmetic2.TorusFourierNs28.ConvexMeasureNs20.prime_eq_lem_20
      Arithmetic2.TorusFourierNs28.ConvexMeasureNs20.mvpoly_poly_surj_eq_lem_6)
    Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.abelian_heights_eq_lem_2272 Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.core_arithmetic_eq_lem_22840 Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332.core_arithmetic_le_lem_4386 G G' lift fibre polynomial_rings_mem_of_has_deriv_deriv_lem

theorem core_arithmetic_prop_lem_872 (K G' : ℕ → ℕ) (hP : Arithmetic2.TorusFourierNs28.TorusFourierNs14.IsPrimeCardAbsLePred K)
    (lift : Arithmetic2.V.EffectiveForm.Lift (fun n => 8 * Arithmetic2.TorusFourierNs28.coreArithmeticDef_444 n * K (2 * n + 1)) G') :
    Arithmetic2.TorusFourierNs28.TorusFourierNs14.IsNormSumIntegralLePred G' :=
  Arithmetic2.TorusFourierNs28.TorusFourierNs14.convex_measure_prop_lem_794
    (Arithmetic2.TorusFourierNs28.TorusFourierNs14.combinatorics_graph_prop_lem_798 Arithmetic2.TorusFourierNs28.TorusFourierNs14.torus_fourier_eq_lem_32 Arithmetic2.TorusFourierNs28.TorusFourierNs14.sumDef_98
      Arithmetic2.TorusFourierNs28.TorusFourierNs14.torus_eq_lem_2 Arithmetic2.TorusFourierNs28.TorusFourierNs14.card_eq_lem_670 Arithmetic2.TorusFourierNs28.TorusFourierNs14.core_arithmetic_eq_lem_13352)
    Arithmetic2.TorusFourierNs28.TorusFourierNs14.core_arithmetic_lt_lem_142 Arithmetic2.TorusFourierNs28.TorusFourierNs14.torus_fourier_eq_lem_2 Arithmetic2.TorusFourierNs28.TorusFourierNs14.logDef_46 _ G' lift
    (Arithmetic2.TorusFourierNs28.TorusFourierNs14.combinatorics_graph_prop_lem_1410 Arithmetic2.TorusFourierNs28.combinatorics_graph_eq_lem_974 Arithmetic2.TorusFourierNs28.TorusFourierNs14.mvpolyPolyDef_1202 K hP)

theorem core_arithmetic_eq_lem_3098 : Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046.IsPolynomialRingsEqPred658 :=
  Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046.combinatorics_graph_prop_lem_1068 Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046.coeff_le_lem_38
    Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046.combinatorics_graph_eq_lem_5524 Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046.combinatorics_graph_eq_lem_1596

end Arithmetic2.TorusFourierNs28.MatrixLinearNs38
