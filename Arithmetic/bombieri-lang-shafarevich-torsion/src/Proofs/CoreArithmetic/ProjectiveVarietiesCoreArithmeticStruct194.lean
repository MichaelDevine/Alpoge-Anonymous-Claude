import Proofs.MatrixLinear.ProjectiveVarietiesDefsFlat
import Proofs.CoreArithmetic.SmoothHypersurfacesCoreArithmeticStruct220

namespace ProjectiveVarieties

structure CoreArithmeticStruct194 : Prop where
  val_fld_3526 : IsIdealIffPred12
  val_fld_324 : IsDerivSumIffPred
  val_fld_3072 : IsIdealCoeffSumExistsPred
  val_fld_6464 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsIdealMatrixIffPred
  val_fld_2112 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsIdealIffPred12 → IsIdealMatrixIffPred → IsIdealExistsPred30
  val_fld_84 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsDerivSumIffPred → IsIdealMatrixIffPred → IsMatrixLinearEqPred2030
  cramer : MatrixLinearNs724
  IsAbsExistsPred204 : ConvexMeasureNs280
  val_fld_4348 : ConvexMeasureNs280 → IsIdealPrimeIffPred2
  radical : IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → IsIdealPrimeIffPred2 → PolynomialRingsDerivativeNs
  schemes_curves_ne_zero_lem_170 : IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → MatrixLinearNs724 → ConvexMeasureNs280 → CoreArithmeticNs18
  val_fld_4662 : IsDerivSumIffPred → MatrixLinearNs724 → IsMatrixLinearIffPred112
  prop_fld_1726 : IsIdealIffPred12 → IsDerivSumIffPred → IsMvpolyPolyIdealExistsPred64
  solutions : IsDerivSumIffPred → IsSumExistsPred86
  free : IsDerivSumIffPred → WittSubspaceNs64
  schemes_curves_eq_lem_3272 : IsDerivSumIffPred → WittSubspaceNs266
  val_fld_1950 : IsIdealMemPred
  reg : IsDerivSumIffPred → WittSubspaceNs64 → WittSubspaceNs266 → IsIdealMemPred → MatrixLinearNs2330
  val_fld_1248 : IsDerivSumIffPred → PolynomialRingsDerivativeNs → CoreArithmeticNs18 → IsMvpolyPolyIdealExistsPred64 → IsSumExistsPred86 → MatrixLinearNs2330 → IsMatrixLinearEqPred784
  val_fld_6188 : IsIdealIffPred12 → IsDerivSumIffPred → MatrixLinearNs724 → PolynomialRingsDerivativeNs → IsMatrixLinearIffPred112 → IsMvpolyPolyIdealExistsPred64 → IsSumExistsPred86 → MatrixLinearNs2330 → IsMatrixLinearEqPred784 → IsMatrixLinearEqPred1886
  val_fld_2086 : IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → PolynomialRingsDerivativeNs → IsSumExistsPred86 → MatrixLinearNs2330 → IsMatrixLinearEqPred1886 → IsMatrixLinearEqPred1126
  val_fld_2124 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → IsIdealMatrixIffPred → IsIdealExistsPred30 → IsMatrixLinearEqPred2030 → IsSubmoduleEqPred2
  val_fld_5356 : IsIdealIffPred12 → IsDerivSumIffPred → MatrixLinearNs724 → IsMatrixLinearIffPred112 → IsInjExistsPred12
  val_fld_5390 : IsDerivSumIffPred → IsInjExistsPred6
  val_fld_5614 : IsIdealIffPred12 → IsDerivSumIffPred → IsSumExistsPred86 → MatrixLinearNs2330 → CombinatoricsGraphNs724
  val_fld_18 : IsIdealIffPred12 → IsDerivSumIffPred → CoreArithmeticNs18 → IsIdealSubmoduleIffPred
  artin_galois_eq_lem_7100 : ComplexAnalyticNs64
  divides : ConvexMeasureNs280 → ComplexAnalyticNs64 → IsMvpolyPolyExistsPred82
  val_fld_5074 : IsDerivSumIffPred → IsIdealPrimeIffPred2 → IsMvpolyPolyExistsPred82 → IsIdealPrimeNormExistsPred → IsNormExistsPred20
  val_fld_3870 : IsDerivSumIffPred → PolynomialRingsDerivativeNs → IsNormExistsPred20 → IsDerivSumNeZeroPred

structure CoreArithmeticStruct364 : Prop where
  subst : SmoothHypersurfaces.IsMvpolyPolyEqPred100
  sat : IsIdealIffPred12
  gen : IsDerivSumIffPred
  field : IsIdealCoeffSumExistsPred
  move : IsIdealMatrixIffPred
  val_fld_2112 : IsIdealExistsPred30
  smooth : IsMatrixLinearEqPred2030
  val_fld_4348 : IsIdealPrimeIffPred2
  radical : PolynomialRingsDerivativeNs
  prop_fld_1726 : IsMvpolyPolyIdealExistsPred64
  val_fld_2086 : IsMatrixLinearEqPred1126
  nice : IsSubmoduleEqPred2
  val_fld_5356 : IsInjExistsPred12
  val_fld_5390 : IsInjExistsPred6
  val_fld_5614 : CombinatoricsGraphNs724
  val_fld_18 : IsIdealSubmoduleIffPred

structure CoreArithmeticStruct302 : Prop extends CoreArithmeticStruct364 where
  matrixSumMatrixDef_20 : IsCoeffEqPred10
  mvpoly_poly_log_height_le_lem_8 : IsSubmoduleCoeffExistsPred
  idealMatrixDetDef : IsSubmoduleMatrixDetExistsPred6

structure CoreArithmeticStruct358 : Prop where
  val_fld_5858 : IsCoeffEqPred10
  val_fld_2196 : IsSubmoduleCoeffExistsPred
  val_fld_1396 : IsSubmoduleMatrixDetExistsPred6
  val_fld_3862 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062
  val_fld_4590 : CoreArithmeticStruct302 → IsTensorLiouvilleExistsPred8
  val_fld_6596 : CoreArithmeticStruct302 → IsComplexAnalyticMemPred10
  val_fld_3678 : CoreArithmeticStruct302 → IsComplexAnalyticEqPred92
  val_fld_1050 : CoreArithmeticStruct302 → IsComplexAnalyticMemPred10 → IsComplexAnalyticEqPred92 → IsComplexAnalyticIffPred2
  tangent : CoreArithmeticStruct302 → IsTensorLiouvilleExistsPred8 → Tangent2
  val_fld_4962 : IsCoeffEqPred10 → SmoothHypersurfaces.Lift → IsMvpolyPolyExistsPred90
  val_fld_286 : IsCoeffEqPred10 → IsMvpolyPolyMatrixExistsPred160
  base : CoreArithmeticStruct302 → SmoothHypersurfaces.PolynomialRingsStruct350 → IsMvpolyPolyExistsPred90 → IsMvpolyPolyMatrixExistsPred160 → Base
  IsSumMemPred8 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → IsComplexAnalyticMemPred10 → IsMvpolyPolyExistsPred90 → IsMvpolyPolyMatrixExistsPred160 → SmoothHypersurfaces.PolynomialRingsStruct176 → IsComplexAnalyticExistsPred26
  val_fld_6446 : SmoothHypersurfaces.IsDerivNormExistsPred → IsAnalyticDerivSumExistsPred
  coeffAbsDef_6 : CoreArithmeticStruct302 → IsAnalyticDerivSumEqPred
  norm_le_of_diff_on_diff_lem_2 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred → IsEuclidEqPred
  positive : SmoothHypersurfaces.IsLinIndepMatrixDetLePred → IsAnalyticDerivSumEqPred → IsMvpolyPolySumNeZeroPred
  val_fld_3434 : CoreArithmeticStruct302 → IsAnalyticDerivSumExistsPred → IsAnalyticDerivSumEqPred → IsPolynomialRingsEqPred304
  val_fld_4682 : CoreArithmeticStruct302 → SmoothHypersurfaces.IsLinIndepMatrixDetLePred → IsAnalyticDerivSumExistsPred → IsAnalyticDerivSumEqPred → IsCoeffNormSumExistsPred
  log_sum_prod_mem_lem_4 : SmoothHypersurfaces.IsDerivNormExistsPred → IsAnalyticDerivSumEqPred → IsEuclidEqPred → IsValLePred10
  combinatorics_graph_eq_lem_2160 : CoreArithmeticStruct302 → SmoothHypersurfaces.IsLinIndepMatrixDetLePred → IsValLePred10 → CombinatoricsGraphNs168
  core : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → SmoothHypersurfaces.PolynomialRingsStruct350 → SmoothHypersurfaces.CoreArithmeticNs50 → IsMvpolyPolySumNeZeroPred → IsPolynomialRingsEqPred304 → IsCoeffNormSumExistsPred → CombinatoricsGraphNs168 → SmoothHypersurfaces.MatrixDetValStruct2 →
    NormStruct10 → Core
  val_fld_2904 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → SmoothHypersurfaces.PolynomialRingsStruct350 → Core → IsMatrixExistsPred130
  core_arithmetic_eq_lem_936 : CoreArithmeticStruct302 → SmoothHypersurfaces.PolynomialRingsStruct350 → IsMvpolyPolyMatrixExistsPred160 → Base → SmoothHypersurfaces.PolynomialRingsStruct120 → SmoothHypersurfaces.SumStruct32 → IsMatrixExistsPred130 → IsComplexAnalyticExistsPred26 → PolynomialRingsNs368
  specialise : IsCoeffEqPred10 → SmoothHypersurfaces.CoreArithmeticNs48 → SmoothHypersurfaces.LogHeightFinrankLogStruct → SmoothHypersurfaces.IsMvpolyPolyFinrankExistsPred40 → ArtinGaloisNs1770
  ideal_prime_exists_lem_2 : MvpolyPolyStruct78
  polynomial_rings_eq_lem_2166 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → PolynomialRingsNs368 → SmoothHypersurfaces.MvpolyPolyValStruct2 → SmoothHypersurfaces.LogHeightFinrankLogStruct → ArtinGaloisNs1770 → MvpolyPolyStruct78 → CoreArithmeticNs1034
  zmodDef_152 : CoreArithmeticStruct302 → IsComplexAnalyticIffPred2 → IsComplexAnalyticEqPred92 → Tangent2 → IsAnalyticDerivSumExistsPred → IsAnalyticDerivSumEqPred → IsDerivSumNeZeroPred → IsTensorLiouvilleEventuallyPred6

structure DerivStruct24 : Prop where
  val_fld_4396 : IsLinIndepMatrixDetIffPred
  val_fld_4814 : CoreArithmeticStruct364 → IsIdealEqPred12
  val_fld_774 : CoreArithmeticStruct364 → IsMatrixLinearEqPred1894
  derive : IsDerivSumExistsPred4
  schemes_curves_prop_of_inj_lem_12 : CoreArithmeticStruct364 → IsIdealLinIndepPrimeExistsPred
  constant : CoreArithmeticStruct364 → IsIdealExistsPred66
  ratio : CoreArithmeticStruct364 → IsLinIndepMatrixDetIffPred → IsIdealExistsPred66 → IsIdealExistsPred32
  val_fld_488 : IsLinIndepMatrixDetIffPred → IsIdealExistsPred18
  val_fld_4968 : CoreArithmeticStruct364 → IsLinIndepMatrixDetIffPred → IsDerivSumExistsPred4 → IsIdealLinIndepPrimeExistsPred → IsIdealExistsPred18 → IsIdealMatrixDetExistsPred
  sep : CoreArithmeticStruct364 → IsLinIndepMatrixDetIffPred → IsIdealEqPred12 → IsIdealExistsPred32 → IsIdealMatrixDetExistsPred → CoreArithmeticNs82
  closure : IsIdealCoeffSumExistsPred → ArtinGaloisNs8
  val_fld_288 : CoreArithmeticStruct302 → IsIdealEqPred12 → ArtinGaloisNs8 → IsValExistsPred22
  val_fld_2512 : CoreArithmeticStruct302 → CoreArithmeticNs82 → ArtinGaloisNs8 → IsValExistsPred22 → IsMatrixLinearLtPred20
  matrixDetZmodDef_4 : IsCoeffEqPred10 → IsMatrixExistsPred208
  convexMeasureDef_208 : IsCoeffEqPred10 → AbelianHeightsNs338
  matrix_linear_eq_lem_10618 : IsCoeffEqPred10 → IsMatrixExistsPred6
  artin_galois_exists_of_submodule_lem : CoreArithmeticStruct302 → IsValExistsPred22 → IsMatrixLinearLtPred20 → IsMatrixExistsPred208 → AbelianHeightsNs338 → IsMatrixExistsPred6 → Stab
  val_fld_3132 : CoreArithmeticStruct302 → IsTensorLiouvilleExistsPred8 → IsSubmoduleIffPred12
  val_fld_5452 : CoreArithmeticStruct302 → Stab → IsSubmoduleIffPred12 → IsValExistsPred94
  val_fld_4302 : CoreArithmeticStruct302 → Stab → IsIdealCardExistsPred
  val_fld_52 : IsCoeffEqPred10 → SmoothHypersurfaces.PolynomialRingsStruct350 → SmoothHypersurfaces.IsMvpolyPolyFinrankExistsPred40 → MvpolyPolyStruct78 → IsFinrankDetCoeffExistsPred
  core_arithmetic_prop_of_prime_lem_8 : CoreArithmeticStruct302 → SmoothHypersurfaces.PrimeSpectrumIdealValStruct2 → IsComplexAnalyticEqPred92 → IsMatrixLinearEqPred1894 → MvpolyPolyStruct78 → ArtinGaloisNs2378
  core_arithmetic_eq_lem_24628 : IsCoeffEqPred10 → SmoothHypersurfaces.PrimeSpectrumIdealValStruct2 → IsTendstoCoeffNormIffPred
  computable_eq_lem_998 : CoreArithmeticStruct302 → SmoothHypersurfaces.PrimeSpectrumIdealValStruct2 → SmoothHypersurfaces.LogHeightFinrankLogStruct → SmoothHypersurfaces.PolynomialRingsNs70 → SmoothHypersurfaces.IsGaloisFinrankExistsPred2 → IsComplexAnalyticIffPred2 → IsValExistsPred22 → IsMatrixLinearLtPred20 → IsValExistsPred94 →
    IsFinrankDetCoeffExistsPred → ArtinGaloisNs2378 → IsTendstoCoeffNormIffPred → ∀ a b, 0 < a → IsFinrankValExistsPred6 a b → WittSubspaceNs344 a b
  global : CoreArithmeticStruct302 → SmoothHypersurfaces.PrimeSpectrumIdealValStruct2 → SmoothHypersurfaces.LogHeightFinrankLogStruct → SmoothHypersurfaces.ArtinGaloisNs760 → IsComplexAnalyticIffPred2 → IsValExistsPred22 → IsMatrixLinearLtPred20 → ArtinGaloisNs2378 → IsTendstoCoeffNormIffPred → IsPrimeSpectrumIdealNormIdealExistsPred50
  core_arithmetic_eq_lem_10868 : CoreArithmeticStruct302 → SmoothHypersurfaces.LogHeightFinrankLogStruct → IsComplexAnalyticIffPred2 → IsIdealCardExistsPred → IsPrimeSpectrumIdealNormIdealExistsPred50 → ∀ a b, 0 < a → WittSubspaceNs344 a b → Szpiro a b
  core_arithmetic_eq_lem_12806 : ∀ a b, Szpiro a b → ArtinGaloisNs1736 a b

theorem core_arithmetic_eq_lem_4248 (f : SmoothHypersurfaces.CoreArithmeticStruct358) (l : CoreArithmeticStruct194) : CoreArithmeticStruct364 :=
  have artin_galois_le_lem_2234 := f.val_fld_954
  have mv := l.val_fld_6464 artin_galois_le_lem_2234
  have polynomial_rings_eq_of_matrix_lem_166 := l.val_fld_2112 artin_galois_le_lem_2234 l.val_fld_3526 mv
  have matrix_linear_le_lem_2338 := l.val_fld_84 artin_galois_le_lem_2234 l.val_fld_324 mv
  have lp := l.val_fld_4348 l.IsAbsExistsPred204
  have mvpoly_poly_tot_deg_exists_lem_18 := l.radical l.val_fld_3526 l.val_fld_324 l.val_fld_3072 lp
  have ge := l.schemes_curves_ne_zero_lem_170 l.val_fld_3526 l.val_fld_324 l.val_fld_3072 l.cramer l.IsAbsExistsPred204
  have ci := l.val_fld_4662 l.val_fld_324 l.cramer
  have nz := l.prop_fld_1726 l.val_fld_3526 l.val_fld_324
  have matrix_linear_le_lem_1054 := l.solutions l.val_fld_324
  have polynomial_rings_eq_lem_3886 := l.reg l.val_fld_324 (l.free l.val_fld_324) (l.schemes_curves_eq_lem_3272 l.val_fld_324) l.val_fld_1950
  have convexMeasureDef_320 := l.val_fld_6188 l.val_fld_3526 l.val_fld_324 l.cramer mvpoly_poly_tot_deg_exists_lem_18 ci nz matrix_linear_le_lem_1054 polynomial_rings_eq_lem_3886 (l.val_fld_1248 l.val_fld_324 mvpoly_poly_tot_deg_exists_lem_18 ge nz matrix_linear_le_lem_1054 polynomial_rings_eq_lem_3886)
  ⟨artin_galois_le_lem_2234, l.val_fld_3526, l.val_fld_324, l.val_fld_3072, mv, polynomial_rings_eq_of_matrix_lem_166, matrix_linear_le_lem_2338, lp, mvpoly_poly_tot_deg_exists_lem_18, nz,
    l.val_fld_2086 l.val_fld_3526 l.val_fld_324 l.val_fld_3072 mvpoly_poly_tot_deg_exists_lem_18 matrix_linear_le_lem_1054 polynomial_rings_eq_lem_3886 convexMeasureDef_320,
    l.val_fld_2124 artin_galois_le_lem_2234 l.val_fld_3526 l.val_fld_324 l.val_fld_3072 mv polynomial_rings_eq_of_matrix_lem_166 matrix_linear_le_lem_2338, l.val_fld_5356 l.val_fld_3526 l.val_fld_324 l.cramer ci,
    l.val_fld_5390 l.val_fld_324, l.val_fld_5614 l.val_fld_3526 l.val_fld_324 matrix_linear_le_lem_1054 polynomial_rings_eq_lem_3886, l.val_fld_18 l.val_fld_3526 l.val_fld_324 ge⟩

theorem core_arithmetic_eq_lem_14382 (f : SmoothHypersurfaces.CoreArithmeticStruct358) (l : CoreArithmeticStruct194) (m : CoreArithmeticStruct358) : CoreArithmeticStruct302 :=
  ⟨core_arithmetic_eq_lem_4248 f l, m.val_fld_5858, m.val_fld_2196, m.val_fld_1396⟩

theorem core_arithmetic_prop_lem_2122 (f : SmoothHypersurfaces.CoreArithmeticStruct358) (x : SmoothHypersurfaces.CoreArithmeticStruct220) (absSumDef_22 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred) (matrix_linear_eq_lem_2540 : NormStruct10) (l : CoreArithmeticStruct194)
    (m : CoreArithmeticStruct358) : PolynomialRingsNs368 :=
  have k := core_arithmetic_eq_lem_14382 f l m
  have el := m.val_fld_3862 k
  have polynomial_rings_eq_lem_4466 := m.coeffAbsDef_6 k
  have polynomial_rings_eq_lem_2330 := m.val_fld_4962 k.matrixSumMatrixDef_20 f.lift
  have sl := m.val_fld_286 k.matrixSumMatrixDef_20
  have co := m.core k el f.val_fld_4424 f.schemes_curves_eq_lem_248 (m.positive f.val_fld_3064 polynomial_rings_eq_lem_4466) (m.val_fld_3434 k (m.val_fld_6446 f.flow) polynomial_rings_eq_lem_4466)
    (m.val_fld_4682 k f.val_fld_3064 (m.val_fld_6446 f.flow) polynomial_rings_eq_lem_4466) (m.combinatorics_graph_eq_lem_2160 k f.val_fld_3064 (m.log_sum_prod_mem_lem_4 f.flow polynomial_rings_eq_lem_4466 (m.norm_le_of_diff_on_diff_lem_2 absSumDef_22)))
    x.submoduleSubmoduleDef_18 matrix_linear_eq_lem_2540
  m.core_arithmetic_eq_lem_936 k f.val_fld_4424 sl (m.base k f.val_fld_4424 polynomial_rings_eq_lem_2330 sl) (f.val_fld_1766 (f.desc f.val_fld_4424)) x.val_fld_2244
    (m.val_fld_2904 k el f.val_fld_4424 co) (m.IsSumMemPred8 k el (m.val_fld_6596 k) polynomial_rings_eq_lem_2330 sl x.val_fld_6454)

theorem core_arithmetic_prop_lem_1042 (f : SmoothHypersurfaces.CoreArithmeticStruct358) (x : SmoothHypersurfaces.CoreArithmeticStruct220) (absSumDef_22 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred) (matrix_linear_eq_lem_2540 : NormStruct10) (l : CoreArithmeticStruct194)
    (m : CoreArithmeticStruct358) : CoreArithmeticNs1034 :=
  have k := core_arithmetic_eq_lem_14382 f l m
  m.polynomial_rings_eq_lem_2166 k (m.val_fld_3862 k) (core_arithmetic_prop_lem_2122 f x absSumDef_22 matrix_linear_eq_lem_2540 l m) x.val_fld_328 f.val_fld_6696
    (m.specialise k.matrixSumMatrixDef_20 f.MatrixLinearNs2798 f.val_fld_6696 f.sizeRoot) m.ideal_prime_exists_lem_2

theorem core_arithmetic_eq_lem_24664 (f : SmoothHypersurfaces.CoreArithmeticStruct358) (polynomial_rings_mem_lem_312 : IsIdealPrimeNormExistsPred) (l : CoreArithmeticStruct194) (m : CoreArithmeticStruct358) : IsTensorLiouvilleEventuallyPred6 :=
  have k := core_arithmetic_eq_lem_14382 f l m
  m.zmodDef_152 k (m.val_fld_1050 k (m.val_fld_6596 k) (m.val_fld_3678 k)) (m.val_fld_3678 k) (m.tangent k (m.val_fld_4590 k)) (m.val_fld_6446 f.flow)
    (m.coeffAbsDef_6 k) (l.val_fld_3870 k.gen k.radical (l.val_fld_5074 k.gen k.val_fld_4348 (l.divides l.IsAbsExistsPred204 l.artin_galois_eq_lem_7100) polynomial_rings_mem_lem_312))

theorem core_arithmetic_eq_lem_4510 {a b : ℕ} (hm : MatrixLinearNs206 a b) (cl : IsTensorLiouvilleEventuallyPred6) (ge : CoreArithmeticNs1034) : IsFinrankValExistsPred6 a b := by
  intro s N n d r
  obtain ⟨c, θ, polynomial_rings_mem_lem_312, tor⟩ := hm N n d (CoreArithmeticNs30 s N d)
  obtain ⟨𝒞, h⟩ := cl s N n d a b θ tor
  obtain ⟨c', hc⟩ := ge s N n d a b c θ 𝒞 polynomial_rings_mem_lem_312 r
  exact ⟨c', fun K _ _ hr M F h0 hF => hc K hr M F h0 ((h K F).2 hF)⟩

theorem matrix_linear_prop_lem_2180 {a b : ℕ} (ha : 0 < a) (ge : IsFinrankValExistsPred6 a b) (f : SmoothHypersurfaces.CoreArithmeticStruct358) (l : CoreArithmeticStruct194) (m : CoreArithmeticStruct358) (t : DerivStruct24) :
    ArtinGaloisNs1736 a b ∧ Szpiro a b :=
  have k := core_arithmetic_eq_lem_14382 f l m
  have matrixLinearDef_800 := k.toCoreArithmeticStruct364
  have convexMeasureDef_662 := m.val_fld_1050 k (m.val_fld_6596 k) (m.val_fld_3678 k)
  have mm := t.val_fld_4814 matrixLinearDef_800
  have cl := t.closure k.field
  have fl := t.val_fld_288 k mm cl
  have sf := t.val_fld_2512 k (t.sep matrixLinearDef_800 t.val_fld_4396 mm (t.ratio matrixLinearDef_800 t.val_fld_4396 (t.constant matrixLinearDef_800))
    (t.val_fld_4968 matrixLinearDef_800 t.val_fld_4396 t.derive (t.schemes_curves_prop_of_inj_lem_12 matrixLinearDef_800) (t.val_fld_488 t.val_fld_4396))) cl fl
  have st := t.artin_galois_exists_of_submodule_lem k fl sf (t.matrixDetZmodDef_4 k.matrixSumMatrixDef_20) (t.convexMeasureDef_208 k.matrixSumMatrixDef_20) (t.matrix_linear_eq_lem_10618 k.matrixSumMatrixDef_20)
  have ta := t.core_arithmetic_prop_of_prime_lem_8 k f.val_fld_6310 (m.val_fld_3678 k) (t.val_fld_774 matrixLinearDef_800) m.ideal_prime_exists_lem_2
  have sz := t.core_arithmetic_eq_lem_24628 k.matrixSumMatrixDef_20 f.val_fld_6310
  have matrix_eq_lem_2602 := t.computable_eq_lem_998 k f.val_fld_6310 f.val_fld_6696
    (f.core_arithmetic_eq_lem_18102 f.val_fld_6310 (f.dualBasis f.reduced) (f.traceDual f.val_fld_6310) f.val_fld_4984) f.val_fld_6668 convexMeasureDef_662 fl sf
    (t.val_fld_5452 k st (t.val_fld_3132 k (m.val_fld_4590 k))) (t.val_fld_52 k.matrixSumMatrixDef_20 f.val_fld_4424 f.sizeRoot m.ideal_prime_exists_lem_2) ta sz a b ha ge
  have h := t.core_arithmetic_eq_lem_10868 k f.val_fld_6696 convexMeasureDef_662 (t.val_fld_4302 k st) (t.global k f.val_fld_6310 f.val_fld_6696 f.glue convexMeasureDef_662 fl sf ta sz) a b ha matrix_eq_lem_2602
  ⟨t.core_arithmetic_eq_lem_12806 a b h, h⟩

theorem core_arithmetic_prop_lem_3326 {a b : ℕ} (ha : 0 < a) (hm : MatrixLinearNs206 a b) (f : SmoothHypersurfaces.CoreArithmeticStruct358) (x : SmoothHypersurfaces.CoreArithmeticStruct220) (absSumDef_22 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred)
    (matrix_linear_eq_lem_2540 : NormStruct10) (polynomial_rings_mem_lem_312 : IsIdealPrimeNormExistsPred) (l : CoreArithmeticStruct194) (m : CoreArithmeticStruct358) (t : DerivStruct24) :
    ArtinGaloisNs1736 a b ∧ Szpiro a b :=
  matrix_linear_prop_lem_2180 ha (core_arithmetic_eq_lem_4510 hm (core_arithmetic_eq_lem_24664 f polynomial_rings_mem_lem_312 l m) (core_arithmetic_prop_lem_1042 f x absSumDef_22 matrix_linear_eq_lem_2540 l m)) f l m t

end ProjectiveVarieties
