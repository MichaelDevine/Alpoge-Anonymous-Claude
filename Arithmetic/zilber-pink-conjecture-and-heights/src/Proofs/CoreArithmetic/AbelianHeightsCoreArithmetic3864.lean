module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic2546
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4
public import Proofs.WittSubspace.AbelianHeightsMatrix230
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart64
public import Proofs.MatrixLinear.AbelianHeightsMatrix108Part2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticDvdPart2
public import Proofs.MatrixLinear.AbelianHeightsAbsSumLePart3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart11
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart8
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart38
public import Proofs.MatrixLinear.AbelianHeightsDetProdMatrix
public import Proofs.ComplexAnalytic.AbelianHeightsMvpolyPolyAnalytic
public import Proofs.MatrixLinear.AbelianHeightsFunctionsMatrixLinearEq
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart3
public import Proofs.CoreArithmetic.AbelianHeightsMatrix738
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbs
public import Proofs.ConvexMeasure.AbelianHeightsMatrixDerivExists
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLtPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_3864
    (h_step_hyp_31770 : IsPolynomialRingsEqPred702) (h_step_hyp_25324 : IsPolynomialRingsEqPred1564)
    (h_step_hyp_60970 : IsPolynomialRingsEqPred1654) (h_step_hyp_57610 : IsPolynomialRingsEqPred354)
    (h_step_hyp_60166 : IsPolynomialRingsEqPred768) (h_step_hyp_17294 : IsPolynomialRingsEqPred1198)
    (h_step_hyp_10312 : IsPolynomialRingsEqPred1260) (h_step_hyp_5704 : IsPolynomialRingsEqPred12)
    (h_step_hyp_1036 : IsPolynomialRingsEqPred346) (h_step_hyp_39260 : IsPolynomialRingsExistsPred488)
    (h_step_hyp_20534 : IsWittSubspaceEqPred1266) (hBD : IsMvpolyPolyWeightedHomogExistsPred6) (h_step_hyp_48964 : IsMvpolyPolyFinrankExistsPred114)
    (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred56) (h_step_hyp_17834 : IsMatrixExistsPred238) (h_step_hyp_26088 : IsMatrixExistsPred10)
    (h_le_hyp_5604 : IsMatrixNeZeroPred4) (h_step_hyp_60528 : IsLinIndepMatrixDerivLtPred)
    (h_step_hyp_9132 : IsMvpolyPolyMatrixExistsPred148) (h_step_hyp_41788 : IsMatrixLinearExistsPred394)
    (h_step_hyp_5758 : IsPolynomialRingsExistsPred380) :
    IsPolynomialRingsExistsPred408 := by
  have h_step_hyp_63146 : IsPolynomialRingsExistsPred38 := core_arithmetic_eq_lem_12314 (h_step_hyp_20534 hBD)
  have hχ : IsMatrixExistsPred114 := core_arithmetic_eq_lem_3090
  have h_step_hyp_46816 : IsMatrixExistsPred60 := core_arithmetic_eq_lem_21412
  have h_step_hyp_49800 : IsMatrixExistsPred8 := matrix_linear_eq_lem_11248 matrix_linear_eq_lem_14128
    (matrix_linear_eq_lem_6786 matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_12620
      abs_eq_lem_774) core_arithmetic_eq_lem_8582 matrix_linear_eq_lem_914
    core_arithmetic_lt_lem_346
  have hprime : IsMatrixPrimeEqPred := complex_analytic_eq_lem_132 matrix_linear_eq_lem_6734
  have h_step_hyp_28724 : IsMvpolyPolyMatrixExistsPred126 := matrix_linear_eq_lem_5516 matrix_linear_eq_lem_6734
    core_arithmetic_eq_lem_23976 h_step_hyp_60528 h_step_hyp_48964
  have h_step_hyp_40704 : IsMatrixExistsPred188 := core_arithmetic_eq_lem_8680 h_step_hyp_17834 h_le_hyp_5604
  have val_fld_1540 : IsMatrixExistsPred64 := h_step_hyp_31770 h_le_hyp_5604
  have h_eq_hyp_1298 : IsMatrixExistsPred100 := h_step_hyp_25324 matrix_linear_eq_lem_3716 h_le_hyp_5604 h_step_hyp_17834
    core_arithmetic_eq_lem_23976 convex_measure_eq_lem_4632
  have hJ2 : IsMatrixExistsPred118 := h_step_hyp_60970 core_arithmetic_eq_lem_23976 h_le_hyp_5604 h_eq_hyp_1298
  have val_fld_1674 : IsMatrixExistsPred260 := h_step_hyp_57610 h_step_hyp_9132 h_le_hyp_5604 h_step_hyp_5954
  have hN2 : IsMatrixExistsPred40 := h_step_hyp_60166 core_arithmetic_eq_lem_6226 val_fld_1674 h_step_hyp_26088 h_step_hyp_17834 hJ2
  have h_step_hyp_50286 : IsMatrixExistsPred150 := h_step_hyp_17294 hN2 core_arithmetic_exists_lem_1232 val_fld_1540
  have hU : ∀ g : ℕ, IsMatrixHasSumNormNeZeroPred g := matrix_linear_eq_lem_2120 fourier_eq_lem
  obtain ⟨hdesc, h_step_hyp_26878⟩ := core_arithmetic_lt_lem_756 matrix_linear_eq_lem_8836
    polynomial_rings_eq_lem_3014 polynomial_rings_eq_lem_1430 matrix_linear_eq_lem_2120
    inj_eq_lem_40 ideal_eq_lem_102
    (fun g M => core_arithmetic_eq_lem_12016 (g := g) (M := M)) matrix_linear_eq_lem_2664
    fourier_eq_lem (fun g M => abs_eq_lem_1494 (g := g) (M := M))
    submodule_eq_lem_86 polynomial_rings_eq_lem_7190 mvpoly_poly_abs_eq_lem_38
  have hconj : IsMatrixLinearExistsPred638 := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => polynomial_rings_eq_lem_3276 M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := h_step_hyp_39260 h_step_hyp_63146 hχ core_arithmetic_eq_lem_8952 h_le_hyp_5604 h_step_hyp_50286
      core_arithmetic_eq_lem_6294 g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have h_step_hyp_43548 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM h_step_hyp_43548
    exact polynomial_rings_eq_lem_1214 polynomial_rings_eq_lem_656 hprime h_step_hyp_28724
      polynomial_rings_exists_lem_462 polynomial_rings_eq_lem_7202 g M hM hg h2 h_step_hyp_43548
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (matrix_linear_eq_lem_6644 core_arithmetic_eq_lem_22248 g M hM (hdesc g M)
          (h_step_hyp_26878 g M hM)))
  have h_step_hyp_3766 : IsMatrixDetExistsPred16 := h_step_hyp_1036 h_step_hyp_40704 h_le_hyp_5604
  have h_step_hyp_41898 : IsMatrixDetExistsPred22 := core_arithmetic_prop_lem_272 h_step_hyp_3766
    (core_arithmetic_prop_lem_2182
      (core_arithmetic_eq_lem_19508 linear_recurrence_eq_lem_910 core_arithmetic_eq_lem_11102))
  have h_step_hyp_11304 : IsMatrixExistsPred234 := h_step_hyp_10312 hN2 core_arithmetic_exists_lem_1232 val_fld_1540
    h_le_hyp_5604 h_step_hyp_40704 (core_arithmetic_prop_lem_3084 h_step_hyp_3766 h_step_hyp_41898)
  have h_step_hyp_42222 : IsMatrixExistsPred54 := core_arithmetic_eq_lem_17438
    cont_matrix_abs_eq_lem_8
    (matrix_linear_prop_lem_2422 cont_matrix_abs_eq_lem_8
      core_arithmetic_exists_lem_1232 h_le_hyp_5604)
    (h_step_hyp_5704 hN2 h_step_hyp_40704 core_arithmetic_eq_lem_9874 val_fld_1540)
  have h_step_hyp_50358 : IsContExistsPred18 :=
    polynomial_rings_prop_lem_1964 h_step_hyp_11304 matrix_linear_eq_lem_914 h_step_hyp_63146 h_step_hyp_42222
  have h_step_hyp_24790 : IsMvpolyPolyMatrixExistsPred38 := polynomial_rings_eq_lem_4996 hχ
    matrix_mem_lem_56 (polynomial_rings_eq_lem_2840 h_step_hyp_46816 h_step_hyp_49800 matrix_linear_eq_lem_914)
    (polynomial_rings_eq_lem_4962 h_step_hyp_63146 hχ h_step_hyp_42222)
    (polynomial_rings_exists_lem_604 prime_eq_lem_94
      prime_eq_lem_126 polynomial_rings_eq_lem_5452 cont_deriv_eq_lem_14
      polynomial_rings_eq_lem_3862
      (polynomial_rings_eq_lem_4754 polynomial_rings_eq_lem_134
        (polynomial_rings_prop_lem_114 convex_measure_eq_lem_4572
          polynomial_rings_eq_lem_1594))
      abs_eq_lem_844 deriv_eq_lem_482)
  have h_step_hyp_54300 : IsMvpolyPolyMatrixExistsPred92 := core_arithmetic_prop_lem_2600
    core_arithmetic_eq_lem_1642 polynomial_rings_eq_lem_6260 h_step_hyp_5758 h_step_hyp_11304 h_step_hyp_50358 h_step_hyp_24790
    (polynomial_rings_eq_lem_5282
      (polynomial_rings_eq_lem_2096 polynomial_rings_eq_lem_364))
    mvpoly_poly_irred_eq_lem_2 matrix_mem_lem_56 core_arithmetic_eq_lem_16514
    matrix_linear_eq_lem_6734 polynomial_rings_eq_lem_954 hχ
    (fun g M => matrix_linear_prop_lem_1298 (matrix_supp_coeff_mem_lem (g := g) (M := M))
      (abs_eq_lem_1408 g M) (hU g))
  have h_step_hyp_10666 : ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixMemPred2 g M hM := fun g M hM =>
    matrix_linear_eq_lem_4230 g M hM
      (matrix_linear_eq_lem_10430 g M hM (matrix_supp_coeff_mem_lem (g := g) (M := M))
        (abs_eq_lem_1408 g M) (hU g) (polynomial_rings_prop_lem_1868 g M hM))
  have hN := witt_subspace_eq_lem_614 h_step_hyp_54300 h_step_hyp_10666
    (artin_galois_eq_lem_7504 artin_galois_eq_lem_10528)
    (coeff_eq_lem_282 (complex_analytic_eq_lem_1032 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448)
      matrix_linear_eq_lem_11114 matrix_linear_eq_lem_6734)
    (matrix_linear_eq_lem_2382 h_step_hyp_28724) h_step_hyp_41788 core_arithmetic_eq_lem_16514 core_arithmetic_le_lem_4582
    core_arithmetic_eq_lem_11892 polynomial_rings_lt_lem_116 h_step_hyp_49800 hχ core_arithmetic_eq_lem_6294
  have hB := core_arithmetic_lt_lem_574 witt_subspace_eq_lem_1770 schemes_curves_eq_lem_2950
    schemes_curves_eq_lem_3534 schemes_curves_eq_lem_2554 schemes_curves_eq_lem_3516
    artin_galois_eq_lem_6092 polynomial_rings_eq_lem_3636 polynomial_rings_eq_lem_5842 hχ
    (witt_subspace_eq_lem_946 h_step_hyp_5758)
  exact core_arithmetic_prop_lem_2680 finrank_eq_lem_204 core_arithmetic_eq_lem_11892
    core_arithmetic_eq_lem_18086 core_arithmetic_eq_lem_6294 core_arithmetic_eq_lem_24476
    polynomial_rings_eq_lem_6838 polynomial_rings_lt_lem_116 hconj hN hB

end Arithmetic2.AbelianHeights
