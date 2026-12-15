module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart13
import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticLe

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

theorem core_arithmetic_le_lem_1800 (Z : CoreArithmeticNs2216 B ι R) (y z : M.F) :
    dist (Z.primeDef_126 (y ⊞₂ z)) (Z.primeDef_126 y ⊞₂ Z.primeDef_126 z) ^ 2 ≤
      2 * (tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254) := by
  have hM : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans B.convex_measure_eq_lem_1214
  have hR : PlacedTensorLiouville.mass_2 (R.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans Z.val_fld_6486
  obtain ⟨m1, n1⟩ := Z.convex_measure_eq_lem_1674 y
  obtain ⟨log_sum_prod_exists_lem, polynomial_rings_not_lem_24⟩ := Z.convex_measure_eq_lem_1674 z
  obtain ⟨-, convexMeasureDef_106⟩ := Z.convex_measure_eq_lem_1674 (y ⊞₂ z)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hR, FilteredRingGrading.convex_measure_eq_lem_3122 hM, m1, log_sum_prod_exists_lem]
  have core_arithmetic_le_lem_4728 := Z.convex_measure_le_lem_922 (y ⊞₂ z) y
  have core_arithmetic_le_lem_2850 := Z.convex_measure_le_lem_922 (y ⊞₂ z) z
  have core_arithmetic_le_lem_3670 := convex_measure_le_lem_3684 (Z.primeDef_126 (y ⊞₂ z)) (Z.primeDef_126 y) (Z.primeDef_126 z)
  have e1 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 y z
  have e2 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 z y
  rw [convex_measure_eq_lem_5090 z y] at e2
  have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3988 y z
  have polynomial_rings_eq_lem_4406 := convex_measure_le_lem_3988 (Z.primeDef_126 y) (Z.primeDef_126 z)
  rw [n1, polynomial_rings_not_lem_24] at polynomial_rings_eq_lem_4406
  have d := abs_le_lem_16 (Z.primeDef_126 (y ⊞₂ z)) (Z.primeDef_126 y ⊞₂ Z.primeDef_126 z)
  rw [convexMeasureDef_106] at d
  have c1 := convex_measure_eq_lem_500 (y ⊞₂ z) y
  have c2 := convex_measure_eq_lem_500 (y ⊞₂ z) z
  have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 z y
  nlinarith

theorem core_arithmetic_le_lem_4172 (Z : CoreArithmeticNs2216 B ι R) {w y z : M.F} (hw : w.integrable_integral_eq_of_tendsto_lem = 0) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hz : z.integrable_integral_eq_of_tendsto_lem = 0) :
    B.norm_iff_lem.b w (B.norm_iff_lem.nu_2 y) + tensorLiouvilleDef_126 w z -
        norm_integral_eq_of_measurable_lem w * √(2 * (tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y z + 2 * norm_integral_eq_of_measurable_lem z)) ≤
      B.norm_iff_lem.b w (B.norm_iff_lem.nu_2 (y ⊞₂ z)) := by
  have hb := AnalyticZeroFree.core_arithmetic_le_lem_4506 B.norm_iff_lem hw hy hz
  have hu := TensorLiouvilleNs6.core_arithmetic_le_lem_2422 Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hz] at hu
  have c1 := convex_measure_eq_lem_500 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 (Z.primeDef_126 y).matrix_linear_eq_lem_3254
  have c2 := convex_measure_eq_lem_500 z y
  have hd : 2 * AnalyticZeroFree.defect B.norm_iff_lem z y ≤ 2 * (tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y z + 2 * norm_integral_eq_of_measurable_lem z) := by
    unfold AnalyticZeroFree.defect
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (convex_measure_eq_zero_lem_728 w)
  linarith

theorem core_arithmetic_le_lem_6470 (Z : CoreArithmeticNs2216 B ι R) {y y' : M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hy' : y'.integrable_integral_eq_of_tendsto_lem = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.norm_iff_lem.nu_2 (t₀ • y)) (B.norm_iff_lem.nu_2 (t₀ • y')) ≤ w) :
    dist (Z.primeDef_126 y) (Z.primeDef_126 y') ^ 2 ≤ norm_integral_eq_of_measurable_lem y' ^ 2 - norm_integral_eq_of_measurable_lem y ^ 2 + 2 * norm_integral_eq_of_measurable_lem y * (w + 2) / t₀ := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t₀ := ht
  have h_step_hyp_46168 : (t₀ • y).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hy, mul_zero]
  have h_eq_zero_hyp_30 : (t₀ • y').integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hy', mul_zero]
  have h1 := (B.norm_iff_lem.convex_measure_eq_zero_lem_526 y (t₀ • y)).1
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_step_hyp_46168, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266] at h1
  have h2 := AnalyticZeroFree.abs_le_lem_266 B.norm_iff_lem hy (B.norm_iff_lem.abs_eq_zero_lem_218 (t₀ • y) (t₀ • y)).2.1
    (B.norm_iff_lem.abs_eq_zero_lem_218 (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := TensorLiouvilleNs6.core_arithmetic_le_lem_2422 Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.convex_measure_eq_lem_1674 y
  obtain ⟨log_sum_prod_exists_lem, polynomial_rings_not_lem_24⟩ := Z.convex_measure_eq_lem_1674 y'
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 (m1.trans hy), AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 (log_sum_prod_exists_lem.trans hy')] at h3
  have d := abs_le_lem_16 (Z.primeDef_126 y) (Z.primeDef_126 y')
  rw [n1, polynomial_rings_not_lem_24] at d
  have hw' := mul_le_mul_of_nonneg_left hw (convex_measure_eq_zero_lem_728 y)
  have key : (t₀ : ℝ) * norm_integral_eq_of_measurable_lem y ^ 2 ≤ t₀ * tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.primeDef_126 y') + norm_integral_eq_of_measurable_lem y * w + 2 * norm_integral_eq_of_measurable_lem y := by linarith
  set X := 2 * norm_integral_eq_of_measurable_lem y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * norm_integral_eq_of_measurable_lem y * (w + 2) := by rw [hX]; field_simp
  have linear_recurrence_eq_lem_500 : 0 ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.primeDef_126 y') - norm_integral_eq_of_measurable_lem y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc matrix_linear_exists_lem_1318
    nlinarith
  linarith

theorem sector {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {y z : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hz : z.integrable_integral_eq_of_tendsto_lem = 0)
    (n : v.T.toConvexMeasureNs1682.X) (hn : v.convex_measure_eq_lem_7024 n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n Chain2.o ^ 2 / (2 * t) -
        (AnalyticZeroFree.defect v ((2 * t) • y) ((2 * t) • z) + AnalyticZeroFree.defect v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        norm_integral_eq_of_measurable_lem (y ⊞₂ z) *
          √((AnalyticZeroFree.defect v ((2 * t) • y) ((2 * t) • z) + AnalyticZeroFree.defect v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with h_step_hyp_21154
  set Y := (2 * t) • y with hY
  set CombinatoricsGraphStruct44 := (2 * t) • z with IsConvexMeasureExistsPred82
  set Δ := AnalyticZeroFree.defect v Y CombinatoricsGraphStruct44 + AnalyticZeroFree.defect v CombinatoricsGraphStruct44 Y with hΔ
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := ht
  have h_log_le_hyp_598 : Y.integrable_integral_eq_of_tendsto_lem = 0 := by rw [hY, FilteredRingGrading.integral_le_lem_12, hy, mul_zero]
  have h_exists_hyp_214 : CombinatoricsGraphStruct44.integrable_integral_eq_of_tendsto_lem = 0 := by rw [IsConvexMeasureExistsPred82, FilteredRingGrading.integral_le_lem_12, hz, mul_zero]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : s.integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_step_hyp_21154, FilteredRingGrading.convex_measure_eq_lem_1062, hy, hz, add_zero]
  have h_measurable_hyp_90 : (t • s).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, polynomial_rings_eq_of_mvpoly_poly_lem_560, mul_zero]
  have h_le_hyp_1738 : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : polynomial_rings_eq_lem_2166 Y CombinatoricsGraphStruct44 (1 / 2) = t • s := by
    rw [convex_measure_eq_lem_7098 _ _ h_le_hyp_1738]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, IsConvexMeasureExistsPred82, smul_smul, smul_smul, h3, h_step_hyp_21154, convex_measure_eq_lem_5054]
  have val_fld_1154 := (v.convex_measure_eq_zero_lem_526 Y Y).2 n hn
  have h_step_hyp_11636 := (v.convex_measure_eq_zero_lem_526 CombinatoricsGraphStruct44 CombinatoricsGraphStruct44).2 n hn
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_log_le_hyp_598] at val_fld_1154
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_exists_hyp_214] at h_step_hyp_11636
  have coreArithmeticDef_1234 : v.b Y n = 2 * t * v.b y n := by
    have h := v.convex_measure_eq_lem_1024 (2 * t) 0 y n
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
    rw [hY, h]
    push_cast
    ring
  have h_eq_hyp_5126 : v.b CombinatoricsGraphStruct44 n = 2 * t * v.b z n := by
    have h := v.convex_measure_eq_lem_1024 (2 * t) 0 z n
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
    rw [IsConvexMeasureExistsPred82, h]
    push_cast
    ring
  have coreArithmeticDef_1150 : norm_integral_eq_of_measurable_lem Y = 2 * t * norm_integral_eq_of_measurable_lem y := by rw [hY, convex_measure_eq_lem_6884]; push_cast; ring
  have h_step_hyp_61738 : norm_integral_eq_of_measurable_lem CombinatoricsGraphStruct44 = 2 * t * norm_integral_eq_of_measurable_lem z := by rw [IsConvexMeasureExistsPred82, convex_measure_eq_lem_6884]; push_cast; ring
  rw [coreArithmeticDef_1234, coreArithmeticDef_1150] at val_fld_1154
  rw [h_eq_hyp_5126, h_step_hyp_61738] at h_step_hyp_11636
  have h_step_hyp_19330 : dist Y CombinatoricsGraphStruct44 = 2 * t * dist y z := by rw [hY, IsConvexMeasureExistsPred82, CoreArithmeticNs3666.convex_measure_eq_zero_lem]; push_cast; ring
  have h_witt_le_hyp := AnalyticZeroFree.core_arithmetic_prop_of_tendsto_lem_2 v h_log_le_hyp_598 h_exists_hyp_214
  rw [h_step_hyp_19330] at h_witt_le_hyp
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) n h_le_hyp_1738
  have h_step_hyp_6388 : dist (v.nu_2 (t • s)) (v.nu_2 Y) ≤ dist (t • s) Y := by
    have h := (v.abs_eq_zero_lem_218 (t • s) Y).1
    rwa [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_measurable_hyp_90, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_log_le_hyp_598] at h
  have h_lt_hyp_1028 : dist (v.nu_2 (t • s)) (v.nu_2 CombinatoricsGraphStruct44) ≤ dist (t • s) CombinatoricsGraphStruct44 := by
    have h := (v.abs_eq_zero_lem_218 (t • s) CombinatoricsGraphStruct44).1
    rwa [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_measurable_hyp_90, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_exists_hyp_214] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y CombinatoricsGraphStruct44 ^ 2 := by
    have h := convex_measure_le_lem_3406 Y CombinatoricsGraphStruct44 Y h_le_hyp_1738
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist CombinatoricsGraphStruct44 (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y CombinatoricsGraphStruct44 ^ 2 := by
    have h := convex_measure_le_lem_3406 Y CombinatoricsGraphStruct44 CombinatoricsGraphStruct44 h_le_hyp_1738
    rw [dist_self, hG, dist_comm CombinatoricsGraphStruct44 Y] at h
    nlinarith [h]
  have card_abs_le_lem_130 : dist (v.nu_2 (t • s)) (v.nu_2 Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y CombinatoricsGraphStruct44 ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_step_hyp_6388 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have norm_sum_le_lem_24 : dist (v.nu_2 (t • s)) (v.nu_2 CombinatoricsGraphStruct44) ^ 2 ≤ (1 / 2) ^ 2 * dist Y CombinatoricsGraphStruct44 ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_lt_hyp_1028 2
    rw [dist_comm (t • s) CombinatoricsGraphStruct44] at h
    linarith
  rw [h_step_hyp_19330] at card_abs_le_lem_130 norm_sum_le_lem_24
  have h_le_hyp_14464 := convex_measure_le_lem_3406 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (v.nu_2 (t • s)) h_le_hyp_1738
  have coreArithmeticDef_430 : 0 ≤ Δ := add_nonneg (AnalyticZeroFree.prime_le_lem_114 v h_log_le_hyp_598 h_exists_hyp_214) (AnalyticZeroFree.prime_le_lem_114 v h_exists_hyp_214 h_log_le_hyp_598)
  have hA : dist (v.nu_2 (t • s)) (polynomial_rings_eq_lem_2166 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [h_le_hyp_14464, h_witt_le_hyp, card_abs_le_lem_130, norm_sum_le_lem_24]
  have hd : dist (v.nu_2 (t • s)) (polynomial_rings_eq_lem_2166 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.convex_measure_eq_zero_lem_526 s (t • s)).1
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 polynomial_rings_eq_of_mvpoly_poly_lem_560, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_measurable_hyp_90, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266] at hbs
  have h_step_hyp_7080 := (v.abs_eq_zero_lem_218 (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (AnalyticZeroFree.abs_le_lem_266 v polynomial_rings_eq_of_mvpoly_poly_lem_560 hn h_step_hyp_7080)).1
  have h_eq_hyp_6180 := dist_triangle n (polynomial_rings_eq_lem_2166 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (1 / 2)) (v.nu_2 (t • s))
  have hdc := dist_comm (polynomial_rings_eq_lem_2166 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (1 / 2)) (v.nu_2 (t • s))
  have hs0 := convex_measure_eq_zero_lem_728 s
  have h_ne_zero_hyp_784 : dist n (v.nu_2 (t • s)) ≤ dist n (polynomial_rings_eq_lem_2166 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h_ne_zero_hyp_784 hs0
  have mvpolyPolyIdealDef_138 : norm_integral_eq_of_measurable_lem s ^ 2 = 2 * norm_integral_eq_of_measurable_lem y ^ 2 + 2 * norm_integral_eq_of_measurable_lem z ^ 2 - dist y z ^ 2 := by
    have h1 := convex_measure_le_lem_3988 y z
    have h2 := abs_le_lem_16 y z
    rw [h_step_hyp_21154]
    linarith
  set A := dist n (polynomial_rings_eq_lem_2166 (v.nu_2 Y) (v.nu_2 CombinatoricsGraphStruct44) (1 / 2)) with h_step_hyp_60346
  have A2 : A ^ 2 ≤ dist n Chain2.o ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have tendsto_norm_eventually_lem : (t : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem s ^ 2 = 2 * t ^ 2 * norm_integral_eq_of_measurable_lem y ^ 2 + 2 * t ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [mvpolyPolyIdealDef_138]; ring
    rw [hΔ]
    linarith [core_arithmetic_mem_lem_832, val_fld_1154, h_step_hyp_11636, h_witt_le_hyp, tendsto_norm_eventually_lem]
  have am : 2 * t * (norm_integral_eq_of_measurable_lem s * A) ≤ t ^ 2 * norm_integral_eq_of_measurable_lem s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * norm_integral_eq_of_measurable_lem s - A)]
  set PolynomialRingsNs1846 := dist n Chain2.o ^ 2 / (2 * (t : ℝ)) with hX1
  set PolynomialRingsNs1210 := Δ / (4 * (t : ℝ)) with hX2
  have e1 : PolynomialRingsNs1846 * (2 * t) = dist n Chain2.o ^ 2 := by rw [hX1]; field_simp
  have e2 : PolynomialRingsNs1210 * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : norm_integral_eq_of_measurable_lem s * A ≤ t * norm_integral_eq_of_measurable_lem s ^ 2 + PolynomialRingsNs1846 - (v.b y n + v.b z n) + PolynomialRingsNs1210 := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc matrix_linear_exists_lem_1318
    linarith
  linarith

theorem core_arithmetic_le_lem_4286 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {u z : FilteredRingGrading 𝔏} (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hz : z.integrable_integral_eq_of_tendsto_lem = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : AnalyticZeroFree.defect v u (r • z) ≤ e) :
    AnalyticZeroFree.defect v z u ≤ e * (1 / r + norm_integral_eq_of_measurable_lem z / norm_integral_eq_of_measurable_lem u) + r * norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
  have h_ne_zero_hyp_1034 : (r • z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (AnalyticZeroFree.prime_le_lem_114 v hu h_ne_zero_hyp_1034).trans he
  have hvu := (v.abs_eq_zero_lem_218 u u).2.1
  have h_step_hyp_30824 := (v.abs_eq_zero_lem_218 (r • z) (r • z)).2.1
  have hB := (v.convex_measure_eq_zero_lem_526 (r • z) (r • z)).2 (v.nu_2 u) hvu
  rw [v.abs_eq_zero_lem_38, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hu, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_ne_zero_hyp_1034, convex_measure_eq_lem_6884] at hB
  have hbs : v.b (r • z) (v.nu_2 u) = r * v.b z (v.nu_2 u) := by
    have h := v.convex_measure_eq_lem_1024 r 0 z (v.nu_2 u)
    rwa [FilteredRingGrading.convex_measure_eq_lem_2798] at h
  rw [hbs] at hB
  have hL := AnalyticZeroFree.abs_le_lem_266 v hu h_step_hyp_30824 hvu
  have hL' := (abs_le.mp hL).1
  rw [AnalyticZeroFree.core_arithmetic_eq_lem_20194 v hu] at hL'
  rw [dist_comm (v.nu_2 (r • z)) (v.nu_2 u)] at hL'
  unfold AnalyticZeroFree.defect at he ⊢
  rw [convex_measure_eq_lem_5064] at he
  rw [convex_measure_eq_lem_500 z u]
  have key : 2 * r * (v.b z (v.nu_2 u) - tensorLiouvilleDef_126 u z) ≤ 2 * e + r ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 := by
    linarith [sq_nonneg (norm_integral_eq_of_measurable_lem u - dist (v.nu_2 u) (v.nu_2 (r • z)))]
  have t1 : v.b z (v.nu_2 u) - tensorLiouvilleDef_126 u z ≤ e / r + r * norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (norm_integral_eq_of_measurable_lem z / norm_integral_eq_of_measurable_lem u) := mul_nonneg e0 (div_nonneg (convex_measure_eq_zero_lem_728 z) (convex_measure_eq_zero_lem_728 u))
  have matrix_linear_le_lem_2088 : e * (1 / r + norm_integral_eq_of_measurable_lem z / norm_integral_eq_of_measurable_lem u) = e / r + e * (norm_integral_eq_of_measurable_lem z / norm_integral_eq_of_measurable_lem u) := by ring
  linarith

theorem convex_measure_eq_of_prime_zmod_lem_30 {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ norm_integral_eq_of_measurable_lem k) (hk : norm_integral_eq_of_measurable_lem k ^ 2 - δ ≤ tensorLiouvilleDef_126 ξ k) (hα : tensorLiouvilleDef_126 α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    tensorLiouvilleDef_126 ξ ζ ≤ tensorLiouvilleDef_126 k ζ + norm_integral_eq_of_measurable_lem ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : tensorLiouvilleDef_126 ξ ζ + t' * tensorLiouvilleDef_126 ξ k ≤ tensorLiouvilleDef_126 ξ (ζ ⊞₂ t' • k) := by
    have h := convex_measure_le_lem_3684 ξ ζ (t' • k)
    rwa [convex_measure_eq_lem_5064] at h
  have h2 : tensorLiouvilleDef_126 ξ (ζ ⊞₂ t' • k) - tensorLiouvilleDef_126 α (ζ ⊞₂ t' • k) ≤ norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := convex_measure_le_lem_66 (ζ ⊞₂ t' • k) ξ α
    rwa [convex_measure_eq_lem_500 (ζ ⊞₂ t' • k) ξ, convex_measure_eq_lem_500 (ζ ⊞₂ t' • k) α] at h
  have h3 : norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) ^ 2 = norm_integral_eq_of_measurable_lem ζ ^ 2 + (t' : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem k ^ 2 + 2 * t' * tensorLiouvilleDef_126 k ζ := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 ζ k]
    ring
  have h4 : norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) * dist ξ α ≤ norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) * norm_integral_eq_of_measurable_lem k :=
    mul_le_mul_of_nonneg_left hd (convex_measure_eq_zero_lem_728 _)
  have h5 : 2 * t' * (norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) * norm_integral_eq_of_measurable_lem k) ≤ norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem k ^ 2 := by
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) - t' * norm_integral_eq_of_measurable_lem k)]
  have core_arithmetic_eq_lem_23628 : (t' : ℝ) * (norm_integral_eq_of_measurable_lem k ^ 2 - δ) ≤ t' * tensorLiouvilleDef_126 ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : tensorLiouvilleDef_126 ξ ζ ≤ 2 * t' * δ + norm_integral_eq_of_measurable_lem (ζ ⊞₂ t' • k) * norm_integral_eq_of_measurable_lem k - t' * norm_integral_eq_of_measurable_lem k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * tensorLiouvilleDef_126 ξ ζ ≤ 2 * t' * (tensorLiouvilleDef_126 k ζ + 2 * t' * δ) + norm_integral_eq_of_measurable_lem ζ ^ 2 := by nlinarith
  have e : norm_integral_eq_of_measurable_lem ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = norm_integral_eq_of_measurable_lem ζ ^ 2 := by field_simp
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureIncNs
