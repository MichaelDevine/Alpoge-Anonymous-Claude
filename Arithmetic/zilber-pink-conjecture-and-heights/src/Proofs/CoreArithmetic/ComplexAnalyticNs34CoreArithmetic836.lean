import Proofs.ArtinGalois.ComplexAnalyticNs34MvpolyPolyEq
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.CoreArithmetic.LFinrankExistsPred138

set_option autoImplicit false
namespace OptimalSubvarieties.ComplexAnalyticNs34
open MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1842 ArtinGaloisNs298

theorem core_arithmetic_prop_lem_836 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (ci : MatrixLinearNs1428.DerivInjStruct) (c2 : MatrixLinearNs1428.MatrixStruct112) (p1 : CurveReduction.PolynomialRingsNs244)
    (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (h3 : CurveReduction.MatrixLinearNs1458) (re : ComplexAnalyticNs108.IsMvpolyPolyExistsPred238) (mvpoly_poly_exists_lem_76 : ComplexAnalyticNs108.IsMvpolyPolyCardExistsPred38) (op : ComplexAnalyticNs108.PolynomialRingsStruct452) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (artin_galois_eq_lem_1364 : CoreArithmeticNs1418.IsFinrankAbsLePred4)
    (f2 : MatrixLinearNs790.MatrixLinearNs1124) (c1 : MatrixLinearNs790.SchemesCurvesNs34) (X : B.CoreArithmeticNs104) (val_fld_146 : IsMatrixLinearIffPred48) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (hq : ∀ g M, 0 < M → ∀ U, U ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 U)
    (core_arithmetic_eq_lem_14142 : IsMvpolyPolyExistsPred112) (lc : ArtinGaloisNs298.L.IsFinrankExistsPred138) :
    ∀ g M, ConvexMeasureSitesNs 8 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → MatrixLinearNs952 g r M (CoreArithmeticNs1418.E 42 R) := fun g M lv r R scheme_eq_lem_284 => by
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _)).trans lv.2⟩
  have hR : CoreArithmeticNs1418.ContainsSpecialLinear R := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).pure.1.1.matrix_linear_mem_of_mvpoly_poly_lem_134.mono scheme_eq_lem_284.1
  refine artin_galois_prop_lem_1802 core_arithmetic_eq_lem_9840 h_step_hyp_16924 prop_fld_68 c0 ci c2 p1 coreArithmeticDef_1672 h3 re mvpoly_poly_exists_lem_76 op artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 f2 c1 X val_fld_146 (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034) (hq g M lv.1) core_arithmetic_eq_lem_14142 core_arithmetic_le_lem_4034 scheme_eq_lem_284 ?_
  rw [← CoreArithmeticNs1418.abs_le_lem_1444 40 1]
  exact lc _ M lv.convex_measure_eventually_lem_2 _ _ ⟨CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 scheme_eq_lem_284.1, (add_add_add_comm g g r r).trans_le (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hR scheme_eq_lem_284.2 scheme_eq_lem_284.2)⟩
end OptimalSubvarieties.ComplexAnalyticNs34
