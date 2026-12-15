module
public import Proofs.CoreArithmetic.ArtinGaloisNs748CompMatrixEq1338
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2152ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs704ConvexMeasureFinite
public import Proofs.ConvexMeasure.ConvexMeasureNs1220ConvexMeasureTendsto
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

open Classical in
def convex_measure_eq_lem_4730 (n : B.T.toConvexMeasureNs1682.X) (z : M.F) : B.T.toConvexMeasureNs1682.X :=
  if h : CoreArithmeticValuesNs B.T n.pt.1 then mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z) else n

variable {B} {n : B.T.toConvexMeasureNs1682.X}

theorem convex_measure_eq_lem_730 (h : CoreArithmeticValuesNs B.T n.pt.1) (z : M.F) :
    convex_measure_eq_lem_4730 B n z = mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z) := by
  unfold convex_measure_eq_lem_4730
  rw [dif_pos h]

theorem convex_measure_eq_zero_lem_216 (h : CoreArithmeticValuesNs B.T n.pt.1) (hn : B.norm_iff_lem.convex_measure_eq_lem_7024 n = 0) {m : B.T.toConvexMeasureNs1682.X}
    (hm : B.norm_iff_lem.convex_measure_eq_lem_7024 m = 0) : (B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.convex_measure_eq_lem_7024 ((mvpoly_poly_eq_lem_4 h).symm m) = 0 := by
  have h1 := Closed2.card_eq_lem_20 h ((mvpoly_poly_eq_lem_4 h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((mvpoly_poly_eq_lem_4 h).symm m).pt.1 = B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 m.pt.1 :=
    congrArg B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (convex_measure_eq_lem_7672 h m)
  have h3 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 m.pt.1 = 0 := hm
  have h4 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 := hn
  show (B.T.core_arithmetic_prop_lem_1400 n.pt.1 h).toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((mvpoly_poly_eq_lem_4 h).symm m).pt.1 = 0
  linarith

theorem convex_measure_eq_lem_330 (h : CoreArithmeticValuesNs B.T n.pt.1) (S : M.Sub Unit) (m : B.T.toConvexMeasureNs1682.X) :
    (B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.T.convexMeasureDef_562 ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.IsPolynomialRingsExistsPred102 S) ((mvpoly_poly_eq_lem_4 h).symm m).pt.1 =
      B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 S) m.pt.1 - B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 S) n.pt.1 := by
  have e := convex_measure_prop_lem_1478 h (B.prop_fld_224 S).1 m.pt.2
  have e2 : ((mvpoly_poly_eq_lem_4 h).symm m).pt.1 = m.pt.1 := convex_measure_eq_lem_7672 h m
  rw [e2]
  exact e

theorem convex_measure_eq_of_cont_lem_54 (v : Place (M.Sub Unit)) {k : v.T.toConvexMeasureNs1682.X} (hk : v.convex_measure_eq_lem_7024 k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k Chain2.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.abs_eq_zero_lem_218 y y').2.2.2.2 k Chain2.o hk v.convex_measure_eq_zero_lem_570
  rw [v.convex_measure_eq_zero_lem_268, v.convex_measure_eq_zero_lem_268, sub_self, sub_zero] at l
  have sqrtNormIntegralDef := FilteredRingGrading.convex_measure_le_lem_4120 v.convex_measure_eq_lem_1214 y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k Chain2.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 * dist k Chain2.o := l
    _ ≤ (2 * dist y y') * dist k Chain2.o := mul_le_mul_of_nonneg_right sqrtNormIntegralDef dist_nonneg
    _ = 2 * dist k Chain2.o * dist y y' := by ring

theorem convex_measure_eq_lem_1288 (h : CoreArithmeticValuesNs B.T n.pt.1) (hn : B.norm_iff_lem.convex_measure_eq_lem_7024 n = 0) (y : M.F) {m : B.T.toConvexMeasureNs1682.X}
    (hm : B.norm_iff_lem.convex_measure_eq_lem_7024 m = 0) :
    (B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.b y ((mvpoly_poly_eq_lem_4 h).symm m) = B.norm_iff_lem.b y m - B.norm_iff_lem.b y n := by
  have hm' := convex_measure_eq_zero_lem_216 h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.b y ((mvpoly_poly_eq_lem_4 h).symm m) = B.norm_iff_lem.b y m - B.norm_iff_lem.b y n := by
    intro y hy
    rw [Place.integral_eq_lem_404 _ y hy _ hm', Place.integral_eq_lem_404 _ y hy _ hm,
      Place.integral_eq_lem_404 _ y hy _ hn, ← MeasureTheory.integral_sub
        (ConvexMeasureNs2152.convex_measure_eq_of_integrable_lem_18 _ hy hm) (ConvexMeasureNs2152.convex_measure_eq_of_integrable_lem_18 _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      convex_measure_eq_lem_330 h (y.step β) m)
  have key := Continuous.ext_on FilteredRingGrading.abs_eq_lem_1412 (convex_measure_eq_of_cont_lem_54 _ hm')
    ((convex_measure_eq_of_cont_lem_54 _ hm).sub (convex_measure_eq_of_cont_lem_54 _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem tendsto_eq_lem_130 (h : CoreArithmeticValuesNs B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 (z.convex_measure_prop_lem (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z))) := by
  have h_sum_hyp_258 : mass_2 (M.Sub Unit) = 1 := B.norm_iff_lem.convex_measure_eq_lem_1214
  have hc : Tendsto (fun k : ℕ => (B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 (z.convex_measure_prop_lem (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.abs_eq_zero_lem_218 (z.convex_measure_prop_lem (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have sqrtNormIntegralDef := FilteredRingGrading.convex_measure_le_lem_4120 B.norm_iff_lem.convex_measure_eq_lem_1214 (z.convex_measure_prop_lem (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have core_arithmetic_le_lem_1308 := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) (hδ k) z
      rw [h_sum_hyp_258, Real.sqrt_one, mul_one, dist_comm] at core_arithmetic_le_lem_1308
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((mvpoly_poly_eq_lem_4 h).continuous.tendsto _).comp hc

theorem convex_measure_prop_lem_268 (h : CoreArithmeticValuesNs B.T n.pt.1) {z : M.F} {a : ℝ} (hz : ConvexMeasureExactNs z a) :
    CoreArithmeticValuesNs B.T (convex_measure_eq_lem_4730 B n z).pt.1 := by
  rw [convex_measure_eq_lem_730 h]
  obtain ⟨φ, hφ⟩ := ConvexMeasureNs704.convex_measure_finite_lem_12 B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := ConvexMeasureNs1220.convex_measure_prop_of_tendsto_lem (tendsto_eq_lem_130 h z hδ) fun k =>
    (congrArg (fun p => B.T.Bounded2 p φ) (convex_measure_eq_lem_2320 h _)).mpr
      (hφ _ (ConvexMeasureExactNs.convex_measure_finite_lem_6 hz (hδ k))
        (ConvexMeasureExactNs.convex_measure_le_lem_586 (ConvexMeasureExactNs.convex_measure_prop_lem hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z)).pt.2, φ, hb⟩

theorem convex_measure_eq_zero_lem_142 (h : CoreArithmeticValuesNs B.T n.pt.1) (z : M.F) : B.norm_iff_lem.convex_measure_eq_lem_7024 (convex_measure_eq_lem_4730 B n z) = B.norm_iff_lem.convex_measure_eq_lem_7024 n := by
  rw [convex_measure_eq_lem_730 h]
  have h0 : (B.T.core_arithmetic_prop_lem_1400 n.pt.1 h).toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z).pt.1 = 0 :=
    ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.abs_eq_zero_lem_218 z z).2.1
  have h1 := Closed2.card_eq_lem_20 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z)).pt.1 =
      B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z).pt.1 :=
    congrArg B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (convex_measure_eq_lem_2320 h _)
  show B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 h ((B.core_arithmetic_prop_lem_1400 n.pt.1 h).norm_iff_lem.nu_2 z)).pt.1 = B.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs748
