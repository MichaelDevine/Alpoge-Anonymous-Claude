import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ArtinGalois.ProjectiveVarietiesWittSubspacePred52
import Proofs.ArtinGalois.ProjectiveVarietiesDefsMvpolyPolyPred170

namespace ProjectiveVarieties

structure CoreArithmeticNs14 : Prop extends CoreArithmeticStruct302 where
  cramer : MatrixLinearNs724
  IsAbsExistsPred204 : ConvexMeasureNs280
  schemes_curves_ne_zero_lem_170 : CoreArithmeticNs18
  val_fld_4662 : IsMatrixLinearIffPred112
  solutions : IsSumExistsPred86
  reg : MatrixLinearNs2330
  val_fld_3862 : IsPolynomialRingsEqPred1062
  val_fld_4590 : IsTensorLiouvilleExistsPred8
  val_fld_6596 : IsComplexAnalyticMemPred10
  val_fld_3678 : IsComplexAnalyticEqPred92
  val_fld_1050 : IsComplexAnalyticIffPred2
  tangent : Tangent2
  val_fld_286 : IsMvpolyPolyMatrixExistsPred160
  base : Base
  IsSumMemPred8 : IsComplexAnalyticExistsPred26
  val_fld_6446 : IsAnalyticDerivSumExistsPred
  coeffAbsDef_6 : IsAnalyticDerivSumEqPred
  norm_le_of_diff_on_diff_lem_2 : IsEuclidEqPred
  specialise : ArtinGaloisNs1770
  ideal_prime_exists_lem_2 : MvpolyPolyStruct78
  val_fld_4396 : IsLinIndepMatrixDetIffPred
  val_fld_4814 : IsIdealEqPred12
  val_fld_774 : IsMatrixLinearEqPred1894
  derive : IsDerivSumExistsPred4
  ratio : IsIdealExistsPred32
  val_fld_488 : IsIdealExistsPred18
  closure : ArtinGaloisNs8
  val_fld_288 : IsValExistsPred22
  val_fld_2512 : IsMatrixLinearLtPred20
  val_fld_5452 : IsValExistsPred94
  val_fld_4302 : IsIdealCardExistsPred
  val_fld_52 : IsFinrankDetCoeffExistsPred
  core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378
  core_arithmetic_eq_lem_24628 : IsTendstoCoeffNormIffPred
  global : IsPrimeSpectrumIdealNormIdealExistsPred50
  val_fld_1978 : NormStruct10
  val_fld_4424 : SmoothHypersurfaces.PolynomialRingsStruct350
  schemes_curves_eq_lem_248 : SmoothHypersurfaces.CoreArithmeticNs50
  flow : SmoothHypersurfaces.IsDerivNormExistsPred
  val_fld_3064 : SmoothHypersurfaces.IsLinIndepMatrixDetLePred
  val_fld_6454 : SmoothHypersurfaces.PolynomialRingsStruct176
  val_fld_2244 : SmoothHypersurfaces.SumStruct32
  submoduleSubmoduleDef_18 : SmoothHypersurfaces.MatrixDetValStruct2
  MatrixLinearNs2798 : SmoothHypersurfaces.CoreArithmeticNs48
  val_fld_6310 : SmoothHypersurfaces.PrimeSpectrumIdealValStruct2
  val_fld_6696 : SmoothHypersurfaces.LogHeightFinrankLogStruct
  sizeRoot : SmoothHypersurfaces.IsMvpolyPolyFinrankExistsPred40
  dualBasis : SmoothHypersurfaces.AbelianHeightsStruct226
  core_arithmetic_eq_lem_18102 : SmoothHypersurfaces.PolynomialRingsNs70
  val_fld_6668 : SmoothHypersurfaces.IsGaloisFinrankExistsPred2

structure CoreArithmeticStruct16 : Prop where
  matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60
  val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654
  val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558
  val_exists_lem_172 : UniformBounds.IsCardValIffPred
  rel : UniformBounds.MvpolyPolyStruct108
  matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134
  sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144
  pow : UniformBounds.ArtinGaloisStruct596
  artin_galois_mem_lem_1100 : UniformBounds.IsMatrixLinearEqPred1546
  artin_galois_eq_lem_2130 : UniformBounds.IsMatrixDetCardExistsPred
  matrix_linear_le_of_matrix_lem_2 : UniformBounds.IsMvpolyPolyExistsPred142

structure CoreArithmeticStruct372 : Prop where
  rings : CoreArithmeticNs14 → SchemesCurvesNs112
  val_fld_5812 : CoreArithmeticNs14 → PolynomialRingsStruct264
  matrix_linear_mem_of_val_lem : CoreArithmeticNs14 → ValStruct42
  val_fld_1066 : CoreArithmeticNs14 → IsPolynomialRingsNeZeroPred34
  val_fld_5772 : CoreArithmeticNs14 → IsPolynomialRingsExistsPred162
  polynomial_rings_le_lem_78 : CoreArithmeticNs14 → WittSubspaceVanishingNs2
  wittDef_14 : CoreArithmeticNs14 → IsPolynomialRingsNeZeroPred6
  val_fld_5140 : CoreArithmeticNs14 → IsPolynomialRingsIffPred42
  patches : CoreArithmeticNs14 → PolynomialRingsStruct264 → IsPolynomialRingsExistsPred162 → IsPolynomialRingsNeZeroPred6 → IsPolynomialRingsIffPred42 → IsPolynomialRingsExistsPred216 → IsPolynomialRingsExistsPred354
  val_fld_6566 : CoreArithmeticNs14 → WittSubspaceVanishingNs2 → IsPolynomialRingsEqPred1438
  val_fld_1860 : CoreArithmeticNs14 → WittSubspaceVanishingNs2 → IsPolynomialRingsEqPred1092
  val_fld_796 : CoreArithmeticNs14 → WittSubspaceVanishingNs2 → IsPolynomialRingsEqPred698
  card_le_lem_860 : CoreArithmeticNs14 → WittSubspaceNs360
  measurable_det_deriv_subset_lem : CoreArithmeticNs14 → ConvexMeasureNs706
  null : CoreArithmeticNs14 → ArtinGaloisNs1422
  val_fld_1960 : CoreArithmeticNs14 → WittSubspaceNs360 → MvpolyPolyNcardStruct
  val_fld_404 : CoreArithmeticNs14 → ConvexMeasureNs706 → ArtinGaloisNs1422 → MvpolyPolyNcardStruct → CombinatoricsGraphNs1060
  val_fld_1934 : CoreArithmeticNs14 → WittSubspaceVanishingNs2 → CombinatoricsGraphNs1060 → IsPolynomialRingsEqPred1470
  irred : CoreArithmeticNs14 → CoreArithmeticStruct16 → Irred
  polynomial_rings_eq_lem_3916 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsIffPred42 → MvpolyPolyCoeffStruct
  val_fld_1984 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsArtinGaloisEqPred404
  val_fld_4908 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsNeZeroPred6 → IsPolynomialRingsIffPred42 → IsArtinGaloisLtPred80
  val_fld_3980 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsArtinGaloisEqPred2126
  val_fld_6650 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsArtinGaloisEqPred2126 → IsArtinGaloisMemPred12
  artin_galois_prop_lem_1672 : CoreArithmeticNs14 → CoreArithmeticStruct16 → ValStruct42 → IsArtinGaloisEqPred2126 → IsArtinGaloisMemPred12 → ComplexAnalyticNs154
  integral : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsNeZeroPred6 → IsPolynomialRingsIffPred42 → ComplexAnalyticNs154 → Integral
  val_fld_6730 : CoreArithmeticNs14 → CoreArithmeticStruct16 → PolynomialRingsStruct264 → IsPolynomialRingsNeZeroPred34 → Integral → IsArtinGaloisExistsPred524
  core_arithmetic_eq_lem_5498 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsNeZeroPred6 → IsArtinGaloisLtPred80 → IsArtinGaloisExistsPred524 → ArtinGaloisNs68
  core_arithmetic_eq_lem_8462 : CoreArithmeticNs14 → CoreArithmeticStruct16 → PolynomialRingsNs2126
  val_fld_4524 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsArtinGaloisExistsPred108
  mvpolyPolyDef_522 : CoreArithmeticNs14 → CoreArithmeticStruct16 → ArtinGaloisNs68 → PolynomialRingsNs2126 → IsArtinGaloisExistsPred108 → IsArtinGaloisEqPred280
  abelianHeightsDef_404 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsMvpolyPolyValExistsPred6
  product : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsMvpolyPolyValExistsPred6 → WittSubspaceNs80
  root : CoreArithmeticNs14 → CoreArithmeticStruct16 → ComplexAnalyticNs2
  wittSubspaceDef_534 : CoreArithmeticNs14 → CoreArithmeticStruct16 → Irred → MvpolyPolyCoeffStruct → IsArtinGaloisEqPred404 → IsArtinGaloisLtPred80 → Integral → IsArtinGaloisEqPred280 → WittSubspaceNs80 → ComplexAnalyticNs2 → MatrixLinearAlgebraNs2
  val_fld_6412 : CoreArithmeticNs14 → IsAbsExistsPred228
  val_fld_2658 : CoreArithmeticNs14 → IsMatrixLinearFrequentlyPred2 → IsMvpolyPolyDerivNeZeroPred
  val_fld_3758 : CoreArithmeticNs14 → IsMatrixLinearFrequentlyPred2
  core_arithmetic_eq_lem_1296 : CoreArithmeticNs14 → IsMonoNeZeroPred
  val_fld_2198 : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMonoNeZeroPred → IsMatrixLinearExistsPred120
  val_fld_4512 : CoreArithmeticNs14 → IsMonoNeZeroPred → IsMatrixSumExistsPred20
  connected : CoreArithmeticNs14 → IsMvpolyPolyAbsNeZeroPred
  bounded : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMonoNeZeroPred → IsMvpolyPolyAbsNeZeroPred → IsMvpolyPolyContExistsPred2 → Bounded2
  convex_measure_prop_of_closed_lem : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMatrixLinearFrequentlyPred2 → IsContNormEventuallyPred → IsMatrixLinearEventuallyPred10
  line : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMatrixLinearFrequentlyPred2 → IsMonoNeZeroPred → IsContNormEventuallyPred → CoreArithmeticNs12
  val_fld_5552 : CoreArithmeticNs14 → IsMonoNeZeroPred → NormSumStruct2
  val_fld_5634 : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMonoNeZeroPred → IsMatrixNormSumLePred
  val_fld_4406 : CoreArithmeticNs14 → IsMatrixLinearExistsPred120 → IsExpSumIntegralExistsPred2
  val_fld_686 : CoreArithmeticNs14 → IsMatrixLinearEqPred262
  val_fld_4272 : CoreArithmeticNs14 → ArtinGaloisNs3144 → MatrixLinearAlgebraNs2 → SchemesCurvesNs112 → IsPolynomialRingsExistsPred354 → IsPolynomialRingsEqPred1438 → IsPolynomialRingsEqPred1092 → IsPolynomialRingsEqPred698 → IsPolynomialRingsEqPred1470 → IsMvpolyPolyDerivNeZeroPred → IsMatrixLinearExistsPred120 → Bounded2 → IsMatrixLinearExistsPred400
  val_fld_2376 : CoreArithmeticNs14 → SchemesCurvesNs112 → IsMonoNeZeroPred → IsMatrixLinearEventuallyPred10 → CoreArithmeticNs12 → NormSumStruct2 → IsMatrixLinearEqPred262 → IsMatrixLinearEqPred26
  mvpolyPolyMvpolyDef_172 : CoreArithmeticNs14 → MatrixLinearStruct176
  val_fld_3276 : CoreArithmeticNs14 → MatrixLinearStruct176 → IsMatrixLinearEqPred262 → IsMatrixLinearEqPred26 → IsMatrixLinearEqPred1236
  core_arithmetic_prop_lem_956 : CoreArithmeticNs14 → PolynomialRingsNs858 → IsMatrixLinearExistsPred400 → IsMatrixSumExistsPred20 → IsMatrixNormSumLePred → IsExpSumIntegralExistsPred2 → IsMatrixLinearEqPred1236 → IsMatrixExistsPred146
  val_fld_342 : CoreArithmeticNs14 → IsMatrixExistsPred146 → IsMatrixLinearExistsPred228
  val_fld_4608 : CoreArithmeticNs14 → MatrixLinearStruct172
  val_fld_3978 : CoreArithmeticNs14 → IsMatrixLinearExistsPred228 → MatrixLinearStruct172 → IsMatrixLinearExistsPred146
  core_arithmetic_eq_lem_24148 : CoreArithmeticNs14 → IsMatrixLinearExistsPred146 → IsMvpolyPolyIdealExistsPred182
  core_arithmetic_eq_lem_22120 : CoreArithmeticNs14 → WittSubspaceNs360 → IsArtinGaloisExistsPred234
  present : CoreArithmeticNs14 → ArtinGaloisNs2168
  val_fld_3378 : CoreArithmeticNs14 → IsMatrixLinearExistsPred146 → IsMvpolyPolyFinrankExistsPred8 → IsDiscrFinrankCoeffExistsPred4
  val_fld_674 : CoreArithmeticNs14 → IsArtinGaloisEqPred1440
  abs_eq_lem_252 : CoreArithmeticNs14 → IsIdealExistsPred42
  val_fld_4546 : CoreArithmeticNs14 → IsFinrankCoeffExistsPred
  defect : CoreArithmeticNs14 → IsArtinGaloisEqPred1440 → IsIdealExistsPred42 → IsFinrankCoeffExistsPred → IsFinrankCoeffValExistsPred
  val_fld_6750 : CoreArithmeticNs14 → IsIdealDiscrFinrankExistsPred
  val_fld_1918 : CoreArithmeticNs14 → IsIdealDiscrFinrankExistsPred → IsDiscrFinrankAbsExistsPred40
  val_fld_3234 : CoreArithmeticNs14 → IsDiscrCoeffValExistsPred
  reduce : CoreArithmeticNs14 → IsFinrankCoeffValExistsPred → IsDiscrFinrankAbsExistsPred40 → IsDiscrCoeffValExistsPred → ArtinGaloisNs86
  core_arithmetic_eq_lem_25452 : CoreArithmeticNs14 → IsDiscrFinrankCoeffExistsPred4 → ArtinGaloisNs86 → ∀ a b, 0 < a → 0 < b → WittSubspaceNs344 a b

theorem core_arithmetic_prop_lem_2386 (f : SmoothHypersurfaces.CoreArithmeticStruct358) (x : SmoothHypersurfaces.CoreArithmeticStruct220) (absSumDef_22 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred) (matrix_linear_eq_lem_2540 : NormStruct10) (l : CoreArithmeticStruct194) (m : CoreArithmeticStruct358)
    (t : DerivStruct24) : CoreArithmeticNs14 :=
  have k := core_arithmetic_eq_lem_14382 f l m
  have matrixLinearDef_800 := k.toCoreArithmeticStruct364
  have gg := m.val_fld_3678 k
  have convexMeasureDef_662 := m.val_fld_1050 k (m.val_fld_6596 k) gg
  have polynomial_rings_eq_lem_2330 := m.val_fld_4962 k.matrixSumMatrixDef_20 f.lift
  have sl := m.val_fld_286 k.matrixSumMatrixDef_20
  have mm := t.val_fld_4814 matrixLinearDef_800
  have cl := t.closure k.field
  have fl := t.val_fld_288 k mm cl
  have mvpoly_poly_tot_deg_exists_lem_18 := t.ratio matrixLinearDef_800 t.val_fld_4396 (t.constant matrixLinearDef_800)
  have sf := t.val_fld_2512 k (t.sep matrixLinearDef_800 t.val_fld_4396 mm mvpoly_poly_tot_deg_exists_lem_18
    (t.val_fld_4968 matrixLinearDef_800 t.val_fld_4396 t.derive (t.schemes_curves_prop_of_inj_lem_12 matrixLinearDef_800) (t.val_fld_488 t.val_fld_4396))) cl fl
  have st := t.artin_galois_exists_of_submodule_lem k fl sf (t.matrixDetZmodDef_4 k.matrixSumMatrixDef_20) (t.convexMeasureDef_208 k.matrixSumMatrixDef_20) (t.matrix_linear_eq_lem_10618 k.matrixSumMatrixDef_20)
  have ta := t.core_arithmetic_prop_of_prime_lem_8 k f.val_fld_6310 gg (t.val_fld_774 matrixLinearDef_800) m.ideal_prime_exists_lem_2
  have sz := t.core_arithmetic_eq_lem_24628 k.matrixSumMatrixDef_20 f.val_fld_6310
  ⟨k, l.cramer, l.IsAbsExistsPred204, l.schemes_curves_ne_zero_lem_170 k.sat k.gen k.field l.cramer l.IsAbsExistsPred204, l.val_fld_4662 k.gen l.cramer, l.solutions k.gen,
    l.reg k.gen (l.free k.gen) (l.schemes_curves_eq_lem_3272 k.gen) l.val_fld_1950, m.val_fld_3862 k, m.val_fld_4590 k, m.val_fld_6596 k, gg, convexMeasureDef_662,
    m.tangent k (m.val_fld_4590 k), sl, m.base k f.val_fld_4424 polynomial_rings_eq_lem_2330 sl, m.IsSumMemPred8 k (m.val_fld_3862 k) (m.val_fld_6596 k) polynomial_rings_eq_lem_2330 sl x.val_fld_6454,
    m.val_fld_6446 f.flow, m.coeffAbsDef_6 k, m.norm_le_of_diff_on_diff_lem_2 absSumDef_22, m.specialise k.matrixSumMatrixDef_20 f.MatrixLinearNs2798 f.val_fld_6696 f.sizeRoot, m.ideal_prime_exists_lem_2, t.val_fld_4396,
    mm, t.val_fld_774 matrixLinearDef_800, t.derive, mvpoly_poly_tot_deg_exists_lem_18, t.val_fld_488 t.val_fld_4396, cl, fl, sf, t.val_fld_5452 k st (t.val_fld_3132 k (m.val_fld_4590 k)),
    t.val_fld_4302 k st, t.val_fld_52 k.matrixSumMatrixDef_20 f.val_fld_4424 f.sizeRoot m.ideal_prime_exists_lem_2, ta, sz,
    t.global k f.val_fld_6310 f.val_fld_6696 f.glue convexMeasureDef_662 fl sf ta sz, matrix_linear_eq_lem_2540, f.val_fld_4424, f.schemes_curves_eq_lem_248, f.flow, f.val_fld_3064, x.val_fld_6454,
    x.val_fld_2244, x.submoduleSubmoduleDef_18, f.MatrixLinearNs2798, f.val_fld_6310, f.val_fld_6696, f.sizeRoot, f.dualBasis f.reduced,
    f.core_arithmetic_eq_lem_18102 f.val_fld_6310 (f.dualBasis f.reduced) (f.traceDual f.val_fld_6310) f.val_fld_4984, f.val_fld_6668⟩

theorem core_arithmetic_prop_lem_3552 (o : CoreArithmeticNs14) (u : CoreArithmeticStruct16) (q : CoreArithmeticStruct372) (val_fld_5230 : ArtinGaloisNs3144) (h_step_hyp_61300 : IsPolynomialRingsExistsPred216) (h_step_hyp_48718 : IsMvpolyPolyContExistsPred2)
    (h_step_hyp_18834 : IsContNormEventuallyPred) (h_step_hyp_37604 : PolynomialRingsNs858) : IsMatrixLinearExistsPred146 ∧ IsMvpolyPolyIdealExistsPred182 :=
  have h_eq_hyp_7482 := q.rings o
  have h_eq_hyp_3934 := q.val_fld_5812 o
  have h_eq_hyp_880 := q.matrix_linear_mem_of_val_lem o
  have h_eq_hyp_5810 := q.val_fld_1066 o
  have h_eq_hyp_1872 := q.val_fld_5772 o
  have h_eq_hyp_1392 := q.polynomial_rings_le_lem_78 o
  have h_eq_hyp_1200 := q.wittDef_14 o
  have h_step_hyp_53664 := q.val_fld_5140 o
  have h_eq_hyp_8166 := q.patches o h_eq_hyp_3934 h_eq_hyp_1872 h_eq_hyp_1200 h_step_hyp_53664 h_step_hyp_61300
  have h_eq_hyp_6102 := q.val_fld_6566 o h_eq_hyp_1392
  have h_eq_hyp_9762 := q.val_fld_1860 o h_eq_hyp_1392
  have h_eq_hyp_1052 := q.val_fld_796 o h_eq_hyp_1392
  have h_eq_hyp_44 := q.card_le_lem_860 o
  have h_step_hyp_32798 := q.measurable_det_deriv_subset_lem o
  have h_step_hyp_1640 := q.null o
  have h_eq_hyp_1814 := q.val_fld_1960 o h_eq_hyp_44
  have h_eq_hyp_1338 := q.val_fld_404 o h_step_hyp_32798 h_step_hyp_1640 h_eq_hyp_1814
  have h_eq_hyp_4882 := q.val_fld_1934 o h_eq_hyp_1392 h_eq_hyp_1338
  have h_eq_hyp_8816 := q.irred o u
  have h_eq_hyp_6118 := q.polynomial_rings_eq_lem_3916 o u h_step_hyp_53664
  have h_eq_hyp_7282 := q.val_fld_1984 o u
  have h_eq_hyp_9630 := q.val_fld_4908 o u h_eq_hyp_1200 h_step_hyp_53664
  have h_eq_hyp_1788 := q.val_fld_3980 o u
  have h_eq_hyp_2084 := q.val_fld_6650 o u h_eq_hyp_1788
  have h_step_hyp_57534 := q.artin_galois_prop_lem_1672 o u h_eq_hyp_880 h_eq_hyp_1788 h_eq_hyp_2084
  have h_eq_hyp_9460 := q.integral o u h_eq_hyp_1200 h_step_hyp_53664 h_step_hyp_57534
  have h_eq_hyp_4594 := q.val_fld_6730 o u h_eq_hyp_3934 h_eq_hyp_5810 h_eq_hyp_9460
  have h_eq_hyp_5602 := q.core_arithmetic_eq_lem_5498 o u h_eq_hyp_1200 h_eq_hyp_9630 h_eq_hyp_4594
  have h_eq_hyp_306 := q.core_arithmetic_eq_lem_8462 o u
  have h_eq_hyp_1994 := q.val_fld_4524 o u
  have h_eq_hyp_2310 := q.mvpolyPolyDef_522 o u h_eq_hyp_5602 h_eq_hyp_306 h_eq_hyp_1994
  have h_eq_hyp_1226 := q.abelianHeightsDef_404 o u
  have h_eq_hyp_7824 := q.product o u h_eq_hyp_1226
  have hRoot := q.root o u
  have h_step_hyp_60552 := q.wittSubspaceDef_534 o u h_eq_hyp_8816 h_eq_hyp_6118 h_eq_hyp_7282 h_eq_hyp_9630 h_eq_hyp_9460 h_eq_hyp_2310 h_eq_hyp_7824 hRoot
  have h_eq_hyp_3450 := q.val_fld_6412 o
  have h_eq_hyp_266 := q.val_fld_2658 o (q.val_fld_3758 o)
  have h_eq_hyp_1014 := q.val_fld_3758 o
  have h_eq_hyp_392 := q.core_arithmetic_eq_lem_1296 o
  have h_eq_hyp_1752 := q.val_fld_2198 o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_392
  have h_eq_hyp_6546 := q.val_fld_4512 o h_eq_hyp_392
  have h_eq_hyp_2882 := q.connected o
  have h_eq_hyp_6090 := q.bounded o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_392 h_eq_hyp_2882 h_step_hyp_48718
  have h_eq_hyp_7234 := q.convex_measure_prop_of_closed_lem o h_eq_hyp_3450 h_eq_hyp_1014 h_step_hyp_18834
  have h_eq_hyp_8652 := q.line o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_1014 h_eq_hyp_392 h_step_hyp_18834
  have h_eq_hyp_1810 := q.val_fld_5552 o h_eq_hyp_392
  have h_eq_hyp_4414 := q.val_fld_5634 o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_392
  have h_eq_hyp_5172 := q.val_fld_4406 o h_eq_hyp_1752
  have h_eq_hyp_9758 := q.val_fld_686 o
  have h_eq_hyp_7376 := q.val_fld_4272 o val_fld_5230 h_step_hyp_60552 h_eq_hyp_7482 h_eq_hyp_8166 h_eq_hyp_6102 h_eq_hyp_9762 h_eq_hyp_1052 h_eq_hyp_4882 h_eq_hyp_266 h_eq_hyp_1752 h_eq_hyp_6090
  have h_eq_hyp_3416 := q.val_fld_2376 o h_eq_hyp_7482 h_eq_hyp_392 h_eq_hyp_7234 h_eq_hyp_8652 h_eq_hyp_1810 h_eq_hyp_9758
  have h_eq_hyp_4228 := q.mvpolyPolyMvpolyDef_172 o
  have h_eq_hyp_7524 := q.val_fld_3276 o h_eq_hyp_4228 h_eq_hyp_9758 h_eq_hyp_3416
  have h_eq_hyp_8540 := q.core_arithmetic_prop_lem_956 o h_step_hyp_37604 h_eq_hyp_7376 h_eq_hyp_6546 h_eq_hyp_4414 h_eq_hyp_5172 h_eq_hyp_7524
  have h_eq_hyp_8292 := q.val_fld_342 o h_eq_hyp_8540
  have h_eq_hyp_1446 := q.val_fld_4608 o
  have h_step_hyp_39340 := q.val_fld_3978 o h_eq_hyp_8292 h_eq_hyp_1446
  have h_eq_hyp_1624 := q.core_arithmetic_eq_lem_24148 o h_step_hyp_39340
  ⟨h_step_hyp_39340, h_eq_hyp_1624⟩

theorem core_arithmetic_eq_lem_19356 (o : CoreArithmeticNs14) (q : CoreArithmeticStruct372) (t : DerivStruct24) (h_step_hyp_39340 : IsMatrixLinearExistsPred146) (h_step_hyp_7372 : IsMvpolyPolyFinrankExistsPred8) : IsMvpolyPolyIdealLtPred16 :=
  have h_eq_hyp_1456 := q.val_fld_3378 o h_step_hyp_39340 h_step_hyp_7372
  have h_eq_hyp_8420 := q.val_fld_674 o
  have h_eq_hyp_9732 := q.abs_eq_lem_252 o
  have h_eq_hyp_6780 := q.val_fld_4546 o
  have h_eq_hyp_3134 := q.defect o h_eq_hyp_8420 h_eq_hyp_9732 h_eq_hyp_6780
  have h_eq_hyp_916 := q.val_fld_6750 o
  have h_eq_hyp_3620 := q.val_fld_1918 o h_eq_hyp_916
  have h_eq_hyp_6524 := q.val_fld_3234 o
  have h_eq_hyp_1352 := q.reduce o h_eq_hyp_3134 h_eq_hyp_3620 h_eq_hyp_6524
  have h_eq_hyp_9344 := q.core_arithmetic_eq_lem_25452 o h_eq_hyp_1456 h_eq_hyp_1352
  fun a b ha hb =>
    have h := t.core_arithmetic_eq_lem_10868 o.toCoreArithmeticStruct302 o.val_fld_6696 o.val_fld_1050 o.val_fld_4302 o.global a b ha (h_eq_hyp_9344 a b ha hb)
    ⟨t.core_arithmetic_eq_lem_12806 a b h, h⟩

end ProjectiveVarieties
