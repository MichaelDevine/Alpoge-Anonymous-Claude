module

public import Proofs.ConvexMeasure.ArtinGaloisNs748ConvexMeasureLe
public import Proofs.CoreArithmetic.ArtinGaloisNs748CardLePred12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

def absDef_84 : Set B.T.toConvexMeasureNs1682.X := {m | B.norm_iff_lem.convex_measure_eq_lem_7024 m = 0}

def absDef_468 : Set B.T.toConvexMeasureNs1682.X := {n | B.norm_iff_lem.convex_measure_eq_lem_7024 n = 0 ∧ CoreArithmeticValuesNs B.T n.pt.1}

variable {B}

namespace CoreArithmeticNs2206

theorem convex_measure_eq_zero_lem_216 {n : B.T.toConvexMeasureNs1682.X} (h : CoreArithmeticValuesNs B.T n.pt.1) (hn : B.norm_iff_lem.convex_measure_eq_lem_7024 n = 0)
    {m : B.T.toConvexMeasureNs1682.X} (hm : B.norm_iff_lem.convex_measure_eq_lem_7024 m = 0) :
    (B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.convex_measure_eq_lem_7024 ((mvpoly_poly_eq_lem_4 h).symm m) = 0 := by
  have h1 := Closed2.card_eq_lem_20 h ((mvpoly_poly_eq_lem_4 h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((mvpoly_poly_eq_lem_4 h).symm m).pt.1 = B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 m.pt.1 :=
    congrArg B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (convex_measure_eq_lem_7672 h m)
  have h3 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 m.pt.1 = 0 := hm
  have h4 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 := hn
  show (B.T.core_arithmetic_prop_lem_1400 n.pt.1 h).toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((mvpoly_poly_eq_lem_4 h).symm m).pt.1 = 0
  linarith

theorem artin_galois_eq_zero_lem_530 {n : B.T.toConvexMeasureNs1682.X} (h : CoreArithmeticValuesNs B.T n.pt.1) : mvpoly_poly_eq_lem_4 h Chain2.o = n :=
  Chain2.ext (Subtype.ext (convex_measure_eq_lem_578 h))

theorem core_arithmetic_eq_zero_lem_258 {z : M.F} (hz : IsCardLePred12 z) : z.matrix_linear_eq_lem_3254 = z := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [show z.integrable_integral_eq_of_tendsto_lem = 0 from hz, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]

theorem core_arithmetic_eq_lem_18422 {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    CoreArithmeticNs176.polynomial_rings_eq_lem_2166 x y t = p := by
  have hc := CoreArithmeticNs176.convex_measure_le_lem_3406 x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem core_arithmetic_eq_lem_8934 {n : B.T.toConvexMeasureNs1682.X} (h : CoreArithmeticValuesNs B.T n.pt.1) (x : (B.T.core_arithmetic_prop_lem_1400 n.pt.1 h).toConvexMeasureNs1682.X) :
    dist (mvpoly_poly_eq_lem_4 h x) n = dist x Chain2.o := by
  have l := (mvpoly_poly_eq_lem_4 h).dist_eq x Chain2.o
  rwa [artin_galois_eq_zero_lem_530 h] at l

end CoreArithmeticNs2206

theorem convex_measure_le_lem_3222 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) : convex_measure_eq_lem_4730 B n 0 = n := by
  rw [convex_measure_eq_lem_730 hn.2, Place.convex_measure_mem_lem_26]
  exact CoreArithmeticNs2206.artin_galois_eq_zero_lem_530 hn.2

theorem core_arithmetic_le_lem_3092 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) {z z' : M.F} (hz : IsCardLePred12 z)
    (hz' : IsCardLePred12 z') : dist (convex_measure_eq_lem_4730 B n z) (convex_measure_eq_lem_4730 B n z') ≤ dist z z' := by
  rw [convex_measure_eq_lem_730 hn.2, convex_measure_eq_lem_730 hn.2]
  refine ((mvpoly_poly_eq_lem_4 hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.abs_eq_zero_lem_218 z z').1
  rw [CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hz, CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hz'] at l
  exact l

theorem core_arithmetic_eq_lem_13170 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) {z : M.F} (hz : IsCardLePred12 z) :
    dist (convex_measure_eq_lem_4730 B n z) n = norm_integral_eq_of_measurable_lem z := by
  rw [convex_measure_eq_lem_730 hn.2]
  exact (CoreArithmeticNs2206.core_arithmetic_eq_lem_8934 hn.2 _).trans
    (((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.abs_eq_zero_lem_38 z).trans (by rw [CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hz]))

theorem core_arithmetic_le_lem_5424 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) {y z : M.F} (hy : IsCardLePred12 y)
    (hz : IsCardLePred12 z) : B.norm_iff_lem.b y n + tensorLiouvilleDef_126 y z ≤ B.norm_iff_lem.b y (convex_measure_eq_lem_4730 B n z) := by
  have hm : B.norm_iff_lem.convex_measure_eq_lem_7024 (convex_measure_eq_lem_4730 B n z) = 0 := (convex_measure_eq_zero_lem_142 hn.2 z).trans hn.1
  have e1 := convex_measure_eq_lem_1288 hn.2 hn.1 y hm
  have matrix_linear_eq_lem_9940 : (mvpoly_poly_eq_lem_4 hn.2).symm (convex_measure_eq_lem_4730 B n z) = (B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.nu_2 z := by
    rw [convex_measure_eq_lem_730 hn.2]
    exact (mvpoly_poly_eq_lem_4 hn.2).symm_apply_apply _
  rw [matrix_linear_eq_lem_9940] at e1
  have e2 := ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.convex_measure_eq_zero_lem_526 y z).1
  rw [CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hy, CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hz] at e2
  linarith

theorem core_arithmetic_le_lem_6154 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) {m : B.T.toConvexMeasureNs1682.X}
    (hm : m ∈ absDef_84 B) {y : M.F} (hy : IsCardLePred12 y) :
    dist m (convex_measure_eq_lem_4730 B n y) ^ 2 ≤ dist m n ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * (B.norm_iff_lem.b y m - B.norm_iff_lem.b y n) := by
  have hm0 : B.norm_iff_lem.convex_measure_eq_lem_7024 m = 0 := hm
  have hm' := CoreArithmeticNs2206.convex_measure_eq_zero_lem_216 hn.2 hn.1 hm0
  have e1 := convex_measure_eq_lem_1288 hn.2 hn.1 y hm0
  have e2 := ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.convex_measure_eq_zero_lem_526 y y).2 _ hm'
  rw [CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hy, e1] at e2
  have d1 : dist m (convex_measure_eq_lem_4730 B n y) = dist ((mvpoly_poly_eq_lem_4 hn.2).symm m) ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.nu_2 y) := by
    rw [convex_measure_eq_lem_730 hn.2]
    calc dist m (mvpoly_poly_eq_lem_4 hn.2 ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.nu_2 y))
        = dist (mvpoly_poly_eq_lem_4 hn.2 ((mvpoly_poly_eq_lem_4 hn.2).symm m)) (mvpoly_poly_eq_lem_4 hn.2 ((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.nu_2 y)) := by
          rw [(mvpoly_poly_eq_lem_4 hn.2).apply_symm_apply]
      _ = _ := (mvpoly_poly_eq_lem_4 hn.2).dist_eq _ _
  have d2 : dist m n = dist ((mvpoly_poly_eq_lem_4 hn.2).symm m) Chain2.o := by
    have l := CoreArithmeticNs2206.core_arithmetic_eq_lem_8934 hn.2 ((mvpoly_poly_eq_lem_4 hn.2).symm m)
    rwa [(mvpoly_poly_eq_lem_4 hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem abs_le_lem_1940 {m m' : B.T.toConvexMeasureNs1682.X} (hm : m ∈ absDef_84 B) (hm' : m' ∈ absDef_84 B)
    {y y' : M.F} (hy : IsCardLePred12 y) (hy' : IsCardLePred12 y') :
    |(B.norm_iff_lem.b y m - B.norm_iff_lem.b y' m) - (B.norm_iff_lem.b y m' - B.norm_iff_lem.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.norm_iff_lem.abs_eq_zero_lem_218 y y').2.2.2.2 m m' hm hm'
  rwa [CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hy, CoreArithmeticNs2206.core_arithmetic_eq_zero_lem_258 hy'] at l

theorem core_arithmetic_eq_zero_lem_76 {m : B.T.toConvexMeasureNs1682.X} (hm : m ∈ absDef_84 B) : B.norm_iff_lem.b 0 m = 0 := by
  have l := B.norm_iff_lem.convex_measure_eq_lem_1024 0 0 0 m
  rw [FilteredRingGrading.convex_measure_eq_lem_2798, CoreArithmeticNs3666.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem core_arithmetic_eq_lem_1544 {m : B.T.toConvexMeasureNs1682.X} (hm : m ∈ absDef_84 B) (ξ : ℝ≥0) {y : M.F}
    (hy : IsCardLePred12 y) : B.norm_iff_lem.b (ξ • y) m = ξ * B.norm_iff_lem.b y m := by
  have l := B.norm_iff_lem.convex_measure_eq_lem_1024 ξ 0 y m
  rwa [FilteredRingGrading.convex_measure_eq_lem_2798] at l

theorem core_arithmetic_eq_lem_15558 {n : B.T.toConvexMeasureNs1682.X} (hn : n ∈ absDef_468 B) {y z : M.F} (hy : IsCardLePred12 y)
    (hz : IsCardLePred12 z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.norm_iff_lem.b y (convex_measure_eq_lem_4730 B n (s.toNNReal • z)) := by
  have h_mem_hyp_3566 : CoreArithmeticNs176.CoreArithmeticNs1718 (fun ξ : ℝ≥0 => convex_measure_eq_lem_4730 B n (ξ • z)) (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254) := by
    intro s t
    show dist (convex_measure_eq_lem_4730 B n (s • z)) (convex_measure_eq_lem_4730 B n (t • z)) = _
    rw [convex_measure_eq_lem_730 hn.2, convex_measure_eq_lem_730 hn.2]
    exact ((mvpoly_poly_eq_lem_4 hn.2).dist_eq _ _).trans (((B.core_arithmetic_prop_lem_1400 n.pt.1 hn.2).norm_iff_lem.abs_eq_zero_lem_218 z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have h_ne_zero_hyp_1960 : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have matrix_linear_exists_lem_288 : convex_measure_eq_lem_4730 B n (((1 - b) • s + b • s').toNNReal • z) =
      CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (convex_measure_eq_lem_4730 B n (s.toNNReal • z)) (convex_measure_eq_lem_4730 B n (s'.toNNReal • z)) b := by
    symm
    apply CoreArithmeticNs2206.core_arithmetic_eq_lem_18422 hb1
    · have r1 := h_mem_hyp_3566 (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := h_mem_hyp_3566 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_ne_zero_hyp_1960,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := h_mem_hyp_3566 (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := h_mem_hyp_3566 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_ne_zero_hyp_1960,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.norm_iff_lem.b y (convex_measure_eq_lem_4730 B n (s.toNNReal • z)) + b • B.norm_iff_lem.b y (convex_measure_eq_lem_4730 B n (s'.toNNReal • z)) ≤
    B.norm_iff_lem.b y (convex_measure_eq_lem_4730 B n (((1 - b) • s + b • s').toNNReal • z))
  rw [matrix_linear_exists_lem_288, smul_eq_mul, smul_eq_mul]
  exact B.norm_iff_lem.abs_le_lem_368 y _ _ b hb1

variable (B)

def TensorLiouvilleNs6.coreArithmeticDef_1344 : CoreArithmeticNs3676 (M.Sub Unit) B.T.toConvexMeasureNs1682.X where
  Z := absDef_84 B
  ComplexAnalyticNs18 := absDef_468 B
  R := convex_measure_eq_lem_4730 B
  b := B.norm_iff_lem.b
  val_fld_1920 := fun _ hn => hn.1
  prop_fld_256 := fun n hn z _ => by
    show B.norm_iff_lem.convex_measure_eq_lem_7024 (convex_measure_eq_lem_4730 B n z) = 0
    rw [convex_measure_eq_zero_lem_142 hn.2]
    exact hn.1
  prop_fld_2328 := fun n hn z _ a ha => ⟨by
    show B.norm_iff_lem.convex_measure_eq_lem_7024 (convex_measure_eq_lem_4730 B n z) = 0
    rw [convex_measure_eq_zero_lem_142 hn.2]
    exact hn.1, convex_measure_prop_lem_268 hn.2 ha⟩
  abs_iff_lem_184 := fun _ hn => convex_measure_le_lem_3222 hn
  prop_fld_1100 := fun _ hn _ _ hz hz' => core_arithmetic_le_lem_3092 hn hz hz'
  prop_fld_1878 := fun _ hn _ hn' z _ => convex_measure_le_lem_2304 hn.2 hn'.2 hn.1 hn'.1 z
  prop_fld_974 := fun _ hn _ hz => core_arithmetic_eq_lem_13170 hn hz
  prop_fld_608 := fun _ hn _ _ hy hz => core_arithmetic_le_lem_5424 hn hy hz
  cmp := fun _ hn _ hm _ hy => core_arithmetic_le_lem_6154 hn hm hy
  core_arithmetic_le_lem_1526 := fun _ hm _ hm' _ _ hy hy' => abs_le_lem_1940 hm hm' hy hy'
  mvpoly_poly_eq_lem_1076 := fun _ hm => core_arithmetic_eq_zero_lem_76 hm
  convex_measure_eq_lem_1024 := fun _ hm ξ _ hy => core_arithmetic_eq_lem_1544 hm ξ hy
  val_fld_226 := fun _ hn _ _ hy hz => core_arithmetic_eq_lem_15558 hn hy hz

end ArtinDedekindLSeries.ArtinGaloisNs748
