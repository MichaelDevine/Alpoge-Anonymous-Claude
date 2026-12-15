import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs1428ConvexMeasureNs1754
import Proofs.CoreArithmetic.MatrixLinearNs1428Core
import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem schemes_curves_eq_lem_1782 (c : MatrixLinearNs2372.MatrixLinearNs1428.Core) (m : MatrixLinearNs2372.MatrixLinearNs1428.ArtinGaloisNs80) (G : PolynomialRingsStruct232) (fl : coreArithmeticDef_1042) (matrix_linear_le_lem_842 : CoreArithmeticStruct312) (fb : IsFinrankExistsPred178) : Ext :=
  have h_step_hyp_14256 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs994 := c.u1 
  have h_step_hyp_44672 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred162 := c.complex_analytic_mem_lem_50 h_step_hyp_14256
  have h_step_hyp_59576 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4 := c.complex_analytic_eq_lem_944 h_step_hyp_44672
  have h_step_hyp_31270 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2 := c.analytic_eq_lem_38 h_step_hyp_44672 h_step_hyp_59576
  have h_step_hyp_11066 : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyAbsStruct10 := c.val_fld_4472 
  have h_step_hyp_42612 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixZmodStruct := c.core_arithmetic_eq_lem_7086 h_step_hyp_11066
  have h_step_hyp_38978 : MatrixLinearNs2372.MatrixLinearNs1428.CardZmodStruct := c.val_fld_3594 h_step_hyp_44672
  have h_step_hyp_37444 : MatrixLinearNs2372.MatrixLinearNs1428.DiffDerivBijStruct := c.val_fld_560 
  have h_step_hyp_46330 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs234 := c.linear_recurrence_eq_lem_500 h_step_hyp_37444
  have h_step_hyp_60182 : MatrixLinearNs2372.MatrixLinearNs1428.IsDiffOnDiffNormLePred8 := c.val_fld_2502 
  have h_step_hyp_14724 : MatrixLinearNs2372.MatrixLinearNs1428.ConvexMeasureNs1344 := c.mvpolyPolyDef_950 
  have h_step_hyp_62830 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820 := c.core_arithmetic_eq_lem_9840 
  have h_step_hyp_50524 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs2978 := c.prop_fld_68 h_step_hyp_14256 h_step_hyp_14724 h_step_hyp_62830
  have h_step_hyp_23724 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticMemPred12 := c.prop_fld_1064 h_step_hyp_14256 h_step_hyp_14724 h_step_hyp_50524
  have h_step_hyp_34580 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs2000 := c.core_arithmetic_eq_lem_20322 h_step_hyp_14256
  have h_step_hyp_53586 : MatrixLinearNs2372.MatrixLinearNs1428.ContStruct10 := c.val_fld_6520 
  have h_step_hyp_47636 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixInjStruct := c.core_arithmetic_le_lem_2092 
  have h_step_hyp_8240 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs124 := c.linear_recurrence_eq_lem_486 h_step_hyp_14256 h_step_hyp_34580 h_step_hyp_47636
  have h_step_hyp_4690 : MatrixLinearNs2372.MatrixLinearNs1428.ConvexMeasureNs200 := c.val_fld_6444 h_step_hyp_14256 h_step_hyp_50524 h_step_hyp_8240
  have h_step_hyp_6014 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs1298 := c.linear_recurrence_eq_lem_320 h_step_hyp_60182
  have h_step_hyp_63066 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred8 := c.val_fld_4228 h_step_hyp_44672 h_step_hyp_31270 h_step_hyp_6014
  have h_step_hyp_56820 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyExistsPred182 := c.val_fld_5036 h_step_hyp_42612 h_step_hyp_46330 h_step_hyp_63066
  have h_step_hyp_39718 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyContEventuallyPred := c.val_fld_1522 
  have h_step_hyp_55660 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolySubmoduleEventuallyPred4 := c.val_fld_236 h_step_hyp_50524 h_step_hyp_38978
  have h_step_hyp_16486 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2844 := matrix_linear_eq_lem_9420 h_step_hyp_50524 h_step_hyp_53586 h_step_hyp_4690 h_step_hyp_56820 h_step_hyp_39718 h_step_hyp_55660
  have h_step_hyp_51632 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticExistsPred48 := c.matrix_det_le_of_cont_lem h_step_hyp_14256 h_step_hyp_14724 h_step_hyp_62830 h_step_hyp_50524 h_step_hyp_23724
  have h_step_hyp_58612 : MatrixLinearNs2372.MatrixLinearNs1428.IsDiffOnDiffCompactExistsPred2 := c.val_fld_5704 
  have h_step_hyp_54038 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticMemPred20 := c.val_fld_6094 
  have h_step_hyp_8316 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2338 := c.a3 
  have h_step_hyp_45878 : MatrixLinearNs2372.MatrixLinearNs1428.IsFinrankContSubmoduleMemPred := c.val_fld_3018 
  have h_step_hyp_36286 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs1828 := c.polynomial_rings_le_lem_1056 
  have h_step_hyp_4290 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyLePred62 := matrix_linear_eq_lem_8734 h_step_hyp_14724 h_step_hyp_50524 h_step_hyp_23724 h_step_hyp_55660 h_step_hyp_54038 h_step_hyp_45878 h_step_hyp_36286
  have h_step_hyp_41348 : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixExistsPred12 := c.hsum 
  have h_step_hyp_17682 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs556 := matrix_linear_eq_lem_4400 h_step_hyp_51632 h_step_hyp_41348 h_step_hyp_16486
  have h_step_hyp_43624 : MatrixLinearNs2372.MatrixLinearNs1428.IsDiffOnDiffCompactExistsPred := c.val_fld_3308 
  have h_step_hyp_11466 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticIffPred10 := c.val_fld_2452 
  have h_step_hyp_29176 : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixLinearNeZeroPred52 := matrix_linear_eq_lem_7616 h_step_hyp_14724 h_step_hyp_50524 h_step_hyp_17682 h_step_hyp_58612 h_step_hyp_43624 h_step_hyp_11466
  have h_step_hyp_26910 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs996 := c.n0 
  have h_step_hyp_13966 : MatrixLinearNs2372.MatrixLinearNs1428.ComplexAnalyticStruct24 := c.val_fld_4862 
  have h_step_hyp_10092 : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyStruct14 := c.val_fld_6506 
  have h_step_hyp_24886 : MatrixLinearNs2372.MatrixLinearNs1428.DerivInjStruct := c.val_fld_2152 
  have h_step_hyp_28722 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100 := c.c0 
  have h_step_hyp_3862 : MatrixLinearNs2372.MatrixLinearNs1428.IsInjExistsPred34 := c.val_fld_6290 h_step_hyp_28722 h_step_hyp_24886
  have h_step_hyp_62368 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyCompactEventuallyPred := c.val_fld_1714 
  have h_step_hyp_58454 : MatrixLinearNs2372.MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred := c.val_fld_1340 h_step_hyp_3862 h_step_hyp_62368
  have h_step_hyp_5614 : MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs34 := c.c1 h_step_hyp_44672 h_step_hyp_3862 h_step_hyp_58454
  have h_step_hyp_7212 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs1186 := m.f1 
  have h_step_hyp_46992 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs1124 := m.f2 
  have h_step_hyp_6930 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs2176 := m.linear_recurrence_eq_lem_228 h_step_hyp_11066 h_step_hyp_58454
  have h_step_hyp_20008 : MatrixLinearNs2372.MatrixLinearNs1428.HasSumDerivExpStruct := m.val_fld_114 
  have h_step_hyp_25658 : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixDerivMemPred2 := m.val_fld_3414 h_step_hyp_20008
  have h_step_hyp_10772 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticLtPred := m.val_fld_3160 
  have h_step_hyp_6748 : MatrixLinearNs2372.MatrixLinearNs1428.AnalyticStruct2 := m.val_fld_2598 
  have h_step_hyp_31894 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticExistsPred36 := m.val_fld_6122 G.core_arithmetic_eq_lem_4188 h_step_hyp_62830 h_step_hyp_44672 h_step_hyp_25658 h_step_hyp_6748
  have h_step_hyp_18194 : MatrixLinearNs2372.MatrixLinearNs1428.IsDetDerivNeZeroPred := det_eventually_lem h_step_hyp_14256 h_step_hyp_44672
  have h_step_hyp_41568 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322 := m.val_fld_3542 h_step_hyp_25658
  have h_step_hyp_19056 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixStruct112 := c.val_fld_4870 h_step_hyp_44672
  have h_step_hyp_48328 : MatrixLinearNs2372.MatrixLinearNs1428.constantZero := c.matrix_linear_eq_lem_4104 
  have h_step_hyp_9152 : MatrixLinearNs2372.MatrixLinearNs1428.NormStruct24 := c.val_fld_70 h_step_hyp_14256 h_step_hyp_34580
  have h_step_hyp_45722 : MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs650 := c.polynomial_rings_eq_lem_4406 h_step_hyp_14256 h_step_hyp_34580 h_step_hyp_48328 h_step_hyp_9152
  have h_step_hyp_6538 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs120 := c.t1 h_step_hyp_14256 h_step_hyp_38978
  have h_step_hyp_53918 : MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceWeightNs10 := c.n1 
  have h_step_hyp_38934 : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyAnalyticStruct := c.val_fld_1828 h_step_hyp_24886
  have h_step_hyp_11520 : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyAnalyticStruct2 := c.val_fld_1404 h_step_hyp_26910
  have h_step_hyp_48442 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs1506 := c.polynomial_rings_le_lem_1756 h_step_hyp_53918 h_step_hyp_38934 h_step_hyp_11520 h_step_hyp_13966
  have h_step_hyp_52148 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred148 := c.val_fld_2420 h_step_hyp_28722 h_step_hyp_53918 h_step_hyp_10092
  have h_step_hyp_31356 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred184 := c.val_fld_6470 h_step_hyp_14256 h_step_hyp_24886
  have h_step_hyp_10034 : MatrixLinearNs2372.MatrixLinearNs1428.ArtinGaloisNs2224 := c.polynomial_rings_le_lem_1608 h_step_hyp_26910 h_step_hyp_10092
  have h_step_hyp_17688 : MatrixLinearNs2372.MatrixLinearNs1428.IsDerivEqZeroPred2 := c.val_fld_2770 h_step_hyp_26910 h_step_hyp_53918 h_step_hyp_38934 h_step_hyp_11520 h_step_hyp_10034
  have h_step_hyp_62098 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2746 := c.val_fld_6070 h_step_hyp_14256 h_step_hyp_34580 h_step_hyp_26910 h_step_hyp_38934 h_step_hyp_11520 h_step_hyp_10034
  have h_step_hyp_14636 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsStruct182 := c.val_fld_2510 h_step_hyp_14256 h_step_hyp_26910 h_step_hyp_53918
  have h_step_hyp_62712 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsStruct418 := c.val_fld_6240 h_step_hyp_48328
  have h_step_hyp_48410 : MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceNs1172 := c.mvpoly_poly_eq_lem_1986 h_step_hyp_26910 h_step_hyp_53918 h_step_hyp_9152 h_step_hyp_14636 h_step_hyp_62712
  have h_step_hyp_25316 : MatrixLinearNs2372.MatrixLinearNs1428.NormStruct38 := c.val_fld_4210 h_step_hyp_14256
  have h_step_hyp_32488 : MatrixLinearNs2372.MatrixLinearNs1428.SumStruct94 := c.val_fld_5112 
  have h_step_hyp_53304 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs1284 := complex_analytic_eq_lem_960 G.f.val_fld_3952 h_step_hyp_46992
  ⟨h_step_hyp_44672, h_step_hyp_31270, h_step_hyp_42612, h_step_hyp_38978, h_step_hyp_46330, h_step_hyp_11066, h_step_hyp_60182, h_step_hyp_14724, h_step_hyp_62830, h_step_hyp_50524, h_step_hyp_14256, h_step_hyp_23724, h_step_hyp_34580, h_step_hyp_53586, h_step_hyp_16486, h_step_hyp_51632, h_step_hyp_58612, h_step_hyp_54038, h_step_hyp_8316, 
    h_step_hyp_4290, fl.val_fld_388, fl.val_fld_346, G.f.val_fld_4024, fl.val_fld_1226, G.f.val_fld_6048, fl.val_fld_5166, fl.val_fld_1450, fl.val_fld_4914, h_step_hyp_29176, G.f.val_fld_5222, G.f.val_fld_1554, 
    G.f.val_fld_5038, h_step_hyp_26910, G.f.val_fld_1194, G.f.val_fld_574, fb.hB1, fl.val_fld_3830, fb.val_fld_5832, fb.val_fld_4704, G.f.val_fld_3636, h_step_hyp_13966, h_step_hyp_10092, h_step_hyp_24886, h_step_hyp_5614, h_step_hyp_7212, h_step_hyp_46992, 
    h_step_hyp_6930, fb.val_fld_3134, h_step_hyp_25658, h_step_hyp_10772, h_step_hyp_31894, h_step_hyp_18194, G.f.val_fld_3952, fb.val_fld_284, h_step_hyp_41568, h_step_hyp_19056, h_step_hyp_45722, h_step_hyp_6538, h_step_hyp_53918, h_step_hyp_48442, h_step_hyp_52148, h_step_hyp_31356, 
    h_step_hyp_17688, h_step_hyp_62098, h_step_hyp_48410, h_step_hyp_25316, h_step_hyp_32488, fl.val_fld_546, h_step_hyp_53304, h_step_hyp_9152, h_step_hyp_28722, h_step_hyp_10034, fl.val_fld_6568, matrix_linear_le_lem_842.val_fld_5256⟩

theorem core_arithmetic_prop_lem_1988 (r : ConvexMeasureNs1754) (c : MatrixLinearNs2372.MatrixLinearNs1428.Core) (m : MatrixLinearNs2372.MatrixLinearNs1428.ArtinGaloisNs80) (G : PolynomialRingsStruct232) (fl : coreArithmeticDef_1042) (matrix_linear_le_lem_842 : CoreArithmeticStruct312) (fb : IsFinrankExistsPred178) :
    CoreArithmeticNs1604 ∧ IsMvpolyPolyExistsPred42 ∧ IsComplexAnalyticLePred2 ∧ IsArtinGaloisExistsPred578 :=
  have h := core_arithmetic_eq_lem_1338 r (schemes_curves_eq_lem_1782 c m G fl matrix_linear_le_lem_842 fb)
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

end OptimalSubvarieties.MatrixLinearNs1428
