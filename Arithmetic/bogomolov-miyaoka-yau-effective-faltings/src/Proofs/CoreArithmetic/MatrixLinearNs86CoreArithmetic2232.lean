import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

theorem core_arithmetic_prop_lem_2232 (l1 : IsMatrixLinearEqPred1724) (sqrtNormIntegralDef : IsMatrixLinearEqPred444) (core_arithmetic_le_lem_1308 : IsMatrixLinearEqPred230) (core_arithmetic_le_lem_2090 : IsSchemesCurvesEqPred292) (core_arithmetic_le_lem_6338 : IsMatrixLinearEqPred1258)
    (core_arithmetic_le_lem_4034 : IsArtinGaloisEqPred1904) (core_arithmetic_le_lem_1406 : IsMatrixLinearEqPred378) (h_dvd_hyp_108 : CombinatoricsGraphValNs) : IsMatrixLinearEqZeroPred40 :=
  have co := core_arithmetic_le_lem_2090 l1 (sqrtNormIntegralDef l1) core_arithmetic_le_lem_1308
  h_dvd_hyp_108 core_arithmetic_le_lem_1308 co (core_arithmetic_le_lem_6338 core_arithmetic_le_lem_1308 co) (core_arithmetic_le_lem_1406 l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_4034)

theorem core_arithmetic_prop_lem_1354 (h1 : IsMatrixLinearEqPred1800) (h2 : IsMatrixLinearEqPred1264) (h3 : IsMatrixLinearEqPred278) (linear_recurrence_eq_lem_486 : IsMatrixLinearEqPred884) (linear_recurrence_eq_lem_500 : IsMatrixLinearEqPred1720)
    (linear_recurrence_eq_lem_320 : IsMatrixLinearEqPred382) (linear_recurrence_eq_lem_844 : IsMatrixLinearEqPred694) (linear_recurrence_eq_lem_372 : IsMatrixLinearEqPred752) (c : LinearRecurrenceNs64) : MatrixLinearStruct8 :=
  have lo := h3 c (h1 c) (h2 c)
  have sumDef_80 := linear_recurrence_eq_lem_486 c (h1 c) lo
  linear_recurrence_eq_lem_372 c (h1 c) (h2 c) sumDef_80 (linear_recurrence_eq_lem_500 c (h1 c) (h2 c) lo sumDef_80) (linear_recurrence_eq_lem_320 c (h1 c) (h2 c) lo sumDef_80) (linear_recurrence_eq_lem_844 c (h1 c) lo sumDef_80)

theorem polynomial_rings_eq_lem_56 (l1 : IsMatrixLinearEqPred1724) (sqrtNormIntegralDef : IsMatrixLinearEqPred444) (core_arithmetic_le_lem_1308 : IsMatrixLinearEqPred230) (core_arithmetic_le_lem_2090 : IsSchemesCurvesEqPred292) (core_arithmetic_le_lem_6338 : IsMatrixLinearEqPred1258)
    (core_arithmetic_le_lem_4034 : IsArtinGaloisEqPred1904) (core_arithmetic_le_lem_1406 : IsMatrixLinearEqPred378) (h_dvd_hyp_108 : CombinatoricsGraphValNs) (val_fld_3436 : IsMatrixLinearEqPred1394) (h1 : IsMatrixLinearEqPred1800) (h2 : IsMatrixLinearEqPred1264)
    (h3 : IsMatrixLinearEqPred278) (h4 : IsMatrixLinearEqPred674) (h5 : IsMatrixLinearEqPred1242) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred1422) (h7 : IsMatrixLinearEqPred1012) (h_dvd_hyp_98 : IsCoreArithmeticEqPred2288)
    (h_eq_hyp_32 : PolynomialRingsNs720) (linear_recurrence_eq_lem_486 : IsMatrixLinearEqPred884) (linear_recurrence_eq_lem_500 : IsMatrixLinearEqPred1720) (linear_recurrence_eq_lem_320 : IsMatrixLinearEqPred382) (linear_recurrence_eq_lem_844 : IsMatrixLinearEqPred694) (linear_recurrence_eq_lem_372 : IsMatrixLinearEqPred752)
    (s1 : IsMatrixLinearEqPred1812) (s2 : IsMatrixLinearEqPred1554) (witt_subspace_eq_lem_2272 : IsMatrixLinearEqPred1960) (m1 : IsMatrixLinearEqPred448) (log_sum_prod_exists_lem : IsMatrixLinearEqPred1234) (abelian_heights_eq_lem_2914 : IsMatrixLinearEqPred1600)
    (val_fld_1812 : IsMatrixLinearEqPred174) (val_fld_5106 : IsMatrixLinearEqPred74) (val_fld_2816 : IsMatrixLinearEqPred394) (val_fld_4138 : IsMatrixLinearEqPred1668) (val_fld_5732 : IsMatrixLinearEqPred476) (val_fld_3294 : IsMatrixLinearEqPred804)
    (val_fld_5118 : IsMatrixLinearEqPred1944) (val_fld_146 : IsMatrixLinearEqPred1108) (val_fld_3750 : IsMatrixLinearEqPred758) (g1 : IsMatrixLinearEqPred728) (g2 : IsMatrixLinearEqPred1224) (coreArithmeticDef_2204 : IsMatrixLinearEqPred1818)
    (artin_galois_eq_lem_10278 : IsMatrixLinearEqPred1594) (artin_galois_eq_lem_1364 : IsMatrixLinearEqPred668) (artin_galois_eq_lem_4184 : IsMatrixLinearEqPred518) (matrix_linear_eq_lem_266 : IsMatrixLinearEqPred1770) (c : LinearRecurrenceNs64) (a : DegStruct10)
    (m : CoreArithmeticNs3288) (f : WittSubspaceWeightsNs4) (r : FinrankSumStruct12) (b : IsLinIndepSubmoduleExistsPred6) (n : IsMatrixLinearExistsPred186) (s : IsMatrixLinearExistsPred14) :
    MatrixLinearStruct8 ∧ CoreArithmeticNs3874 ∧ IsMatrixLinearEqZeroPred38 ∧ IsMatrixLinearEqPred1982 :=
  have v := core_arithmetic_prop_lem_2232 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 core_arithmetic_le_lem_4034 core_arithmetic_le_lem_1406 h_dvd_hyp_108
  have p := core_arithmetic_prop_lem_1354 h1 h2 h3 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 c
  have co := h1 c
  have la := h2 c
  have lo := h3 c co la
  have cs := h4 c co la lo
  have core_arithmetic_eq_lem_17194 := core_arithmetic_eq_lem_23628 c co lo
  have sumDef_80 := linear_recurrence_eq_lem_486 c co lo
  have matrix_linear_iff_lem_120 := m1 c a m f
  have rc := log_sum_prod_exists_lem c m f co matrix_linear_iff_lem_120
  have matrix_linear_exists_lem_470 := abelian_heights_eq_lem_2914 c m f la matrix_linear_iff_lem_120
  have norm_le_lem_972 := val_fld_1812 c m co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470
  have absDef_184 := val_fld_4138 c co la lo matrix_linear_iff_lem_120 rc norm_le_lem_972 (val_fld_5106 a) (val_fld_2816 c m f r co la lo matrix_linear_iff_lem_120 rc)
  have lt := val_fld_146 core_arithmetic_eq_lem_17194 (witt_subspace_eq_lem_2272 c co la v (s1 cs) (s2 c m)) matrix_linear_iff_lem_120 norm_le_lem_972 absDef_184 (val_fld_5732 c m f r co matrix_linear_iff_lem_120 rc) (val_fld_3294 m f matrix_linear_iff_lem_120)
    (val_fld_5118 c f co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 norm_le_lem_972)
  ⟨p, g2 c a, coreArithmeticDef_2204 a n p (g2 c a) (val_fld_3750 c m f co lo sumDef_80 (linear_recurrence_eq_lem_500 c co la lo sumDef_80) matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 norm_le_lem_972 absDef_184) (g1 c a m f b),
    matrix_linear_eq_lem_266 a s b (artin_galois_eq_lem_10278 c a) (artin_galois_eq_lem_4184 c a m b la lo core_arithmetic_eq_lem_17194 (h_dvd_hyp_98 c co la (h7 c co lo) (h5 c co la v cs)) (h_eq_hyp_32 c co val_fld_3436) lt
      (artin_galois_eq_lem_1364 c (g2 c a)))⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
