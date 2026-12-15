module

public import Proofs.CoreArithmetic.ConvexMeasureNs222CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1810Matrix394
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegral34Part2
import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureEqPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 MeasureTheory
open scoped NNReal

namespace ConvexMeasureNs844

theorem abs_le_lem_2178 (t : ℝ≥0) (s : ℝ) : FilteredRingGrading.ConvexMeasureNs412 fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem convex_measure_eq_lem_3298 (t : ℝ≥0) : FilteredRingGrading.ConvexMeasureNs412 fun a : ℝ => (t : ℝ) * a := by
  simpa using abs_le_lem_2178 t 0

theorem convex_measure_eq_lem_7480 {L : Type*} [CoreArithmeticExtendNs4 L] (t : ℝ≥0) (s : ℝ) (x : FilteredRingGrading L) :
    FilteredRingGrading.comp (fun a => (t : ℝ) * a + s) (abs_le_lem_2178 t s) x = (t • x).convex_measure_eq_lem_126 s := by
  rw [FilteredRingGrading.convex_measure_eq_lem_1244 t (convex_measure_eq_lem_3298 t) x]
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.abs_le_lem_2240, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.abs_le_lem_2240]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem combinatorics_graph_le_lem_898 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + norm_integral_eq_of_measurable_lem V ^ 2 - 2 * (tensorLiouvilleDef_126 W V - tensorLiouvilleDef_126 O V) := by
  have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 W O V
  have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3988 O V
  have e1 : tensorLiouvilleDef_126 W (O ⊞₂ V) = (norm_integral_eq_of_measurable_lem W ^ 2 + norm_integral_eq_of_measurable_lem (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : tensorLiouvilleDef_126 W O = (norm_integral_eq_of_measurable_lem W ^ 2 + norm_integral_eq_of_measurable_lem O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

theorem convex_measure_eq_lem_1670 (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    FilteredRingGrading.ConvexMeasureNs412 fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem convex_measure_le_lem_1150 {u v L : ℝ} (abs_sum_le_lem_246 : 0 ≤ v) (h_step_hyp_16782 : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (abs_sum_le_lem_246.trans h_step_hyp_16782), sub_zero]
    nlinarith [mul_nonneg abs_sum_le_lem_246 (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with h_log_le_hyp_706 | h_log_le_hyp_706
    · rw [min_eq_left h_log_le_hyp_706, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right h_log_le_hyp_706]
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_hyp_16782) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem abs_le_lem_176 {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have h_lt_hyp_1746 : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with core_arithmetic_eq_lem_15176
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have h_eq_hyp_8490 : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 h_lt_hyp_1746.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 h_lt_hyp_1746
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end ConvexMeasureNs844

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_det_ne_zero_lem_22 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : matrixMatrixDef_62 g ≠ 0 := by
  intro h
  simp only [matrixMatrixDef_62, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem convex_measure_eq_of_matrix_det_lem_14 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).schemes_curves_eq_lem_2 = (q : ℝ≥0) • (c.convex_measure_eq_lem_120 p).schemes_curves_eq_lem_2 := by
  refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.convex_measure_eq_lem_120 p).schemes_curves_eq_lem_2).real (Set.Ici a) = (q : ℝ) * (c.convex_measure_eq_lem_120 p).schemes_curves_eq_lem_2.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, FilteredRingGrading.convex_measure_eq_lem_1800, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  change (q : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((c.step a).convex_measure_eq_lem_120 p) = ConvexMeasureNs826.matrixLinearDef_900 ((c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q)
  rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, MatrixLinearNs1896.convex_measure_eq_lem_3672 (hg := hg)]

theorem integral_le_lem (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    {z : M.F} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(norm_integral_eq_of_measurable_lem a' ^ 2 + c.convexMeasureDef_492 c / κ ^ 2 - 2 * c.convex_measure_le_lem_46 g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have matrix_linear_mem_lem_1702 : (t : ℝ) = κ⁻¹ := rfl
  have h_lt_hyp_1746 : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := norm_integral_eq_of_measurable_lem a' ^ 2 + c.convexMeasureDef_492 c / κ ^ 2 - 2 * c.convex_measure_le_lem_46 g a' / κ with hT
  set F : ℕ → ℝ := fun q => norm_integral_eq_of_measurable_lem a' ^ 2 + (t : ℝ) ^ 2 * c.convexMeasureDef_492 c -
    2 * (t : ℝ) * ((tensorLiouvilleDef_126 (convexMeasureDef_428 a' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) / q) with hF
  have h_le_hyp_9538 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (norm_integral_eq_of_measurable_lem a' ^ 2 + (t : ℝ) ^ 2 * c.convexMeasureDef_492 c) - 2 * (t : ℝ) * c.convex_measure_le_lem_46 g a' := by
      rw [hT, matrix_linear_mem_lem_1702]; ring
    rw [e1]
    refine (((CoreArithmeticNs2430.tendsto_eq_lem_384 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := matrix_det_ne_zero_lem_22 hg
  set f : M.F := c.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) with hf
  have matrix_eq_lem_2288 : dist (t • f) a' ≤ √T := by
    have h_step_hyp_30434 : c.convexMeasureDef_492 c = norm_integral_eq_of_measurable_lem f ^ 2 := CoreArithmeticNs2430.matrix_linear_le_lem_1108 c hp
    have hcon : c.convex_measure_le_lem_46 g a' ≤ tensorLiouvilleDef_126 a' f := CoreArithmeticNs2430.convex_measure_le_lem_3826 hg c a'
    have e1 : tensorLiouvilleDef_126 a' (t • f) = (norm_integral_eq_of_measurable_lem a' ^ 2 + norm_integral_eq_of_measurable_lem (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_6884, matrix_linear_mem_lem_1702] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.convex_measure_le_lem_46 g a' ≤ κ⁻¹ * tensorLiouvilleDef_126 a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.convexMeasureDef_492 c / κ ^ 2 = (κ⁻¹ * norm_integral_eq_of_measurable_lem f) ^ 2 := by rw [h_step_hyp_30434]; field_simp
    have matrix_linear_eq_lem_9940 : 2 * c.convex_measure_le_lem_46 g a' / κ = 2 * (κ⁻¹ * c.convex_measure_le_lem_46 g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, matrix_linear_eq_lem_9940]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(FilteredRingGrading.complex_analytic_eq_lem_698 f z), p.2 ∈ Set.Icc (-(MatrixLinearNs1918 : ℝ)) MatrixLinearNs1918 := by
    have h1 : z.step (-(MatrixLinearNs1918 : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (MatrixLinearNs1918 : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (MatrixLinearNs1918 : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (MatrixLinearNs1918 : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := FilteredRingGrading.convex_measure_mem_lem_190 h1 h2
    rw [← FilteredRingGrading.convex_measure_eq_lem_2862 f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have h_coeff_nat_deg_eq_hyp := ConvexMeasureNs844.abs_le_lem_2178 t (MatrixLinearNs1918 : ℝ)
  have h_step_hyp_9172 := ConvexMeasureNs844.convex_measure_eq_lem_1670 t (MatrixLinearNs1918 : ℝ) (2 * (MatrixLinearNs1918 : ℝ)) (by positivity)
  have h_norm_lt_hyp_44 : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(FilteredRingGrading.complex_analytic_eq_lem_698 f z) := by
    have e := FilteredRingGrading.integral_eq_lem_296 (FilteredRingGrading.tensorLiouvilleDef_6 t f) (FilteredRingGrading.tensorLiouvilleDef_6 1 z)
    rw [FilteredRingGrading.convex_measure_eq_lem_6924, integral_map (by fun_prop) (by fun_prop)] at e
    rw [FilteredRingGrading.convex_measure_eq_lem_14]
    conv_lhs => rw [← FilteredRingGrading.convex_measure_eq_lem_7410 z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (FilteredRingGrading.complex_analytic_eq_lem_698 f z) := by
    have h := (((FilteredRingGrading.convex_measure_eq_lem_2558 f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((FilteredRingGrading.integrable_eq_lem_28 f z).const_mul (2 * (t : ℝ)))).add (FilteredRingGrading.convex_measure_eq_lem_464 f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (FilteredRingGrading.comp _ h_coeff_nat_deg_eq_hyp (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) (FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := FilteredRingGrading.ConvexMeasureNs2082.integral_eq_lem_262 _ _ h_coeff_nat_deg_eq_hyp h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
    rw [convex_measure_eq_of_matrix_det_lem_14 c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + MatrixLinearNs1918 - min (max ((t : ℝ) * a + MatrixLinearNs1918) 0) (2 * (MatrixLinearNs1918 : ℝ))) ^ 2 ∂f.schemes_curves_eq_lem_2 ≤
        dist (t • f) z ^ 2 := by
      rw [h_norm_lt_hyp_44, ← FilteredRingGrading.convex_measure_eq_lem_5260 f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := ConvexMeasureNs844.convex_measure_le_lem_1150 (u := (t : ℝ) * p.1 + MatrixLinearNs1918) (v := p.2 + MatrixLinearNs1918) (L := 2 * (MatrixLinearNs1918 : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (FilteredRingGrading.comp _ h_coeff_nat_deg_eq_hyp (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) (FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have h_eq_hyp_7540 : ∀ q : ℕ, dist (FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold absMvpolyPolyDef_2
    have hd := FilteredRingGrading.ConvexMeasureNs2082.integral_eq_lem_262 _ _ h_step_hyp_9172 (core_arithmetic_le_lem_4216 hκ b MatrixLinearNs1918 θ) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
    have core_arithmetic_eq_of_matrix_lem_356 := FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_of_measurable_abs_lem (μ := (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).schemes_curves_eq_lem_2)
      (f := fun a => min (max ((t : ℝ) * a + MatrixLinearNs1918) 0) (2 * (MatrixLinearNs1918 : ℝ)) - IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ a) h_lt_hyp_1746.le hd
      (ae_of_all _ fun a => ?_)
    · rw [FilteredRingGrading.convex_measure_eq_lem_3834, ConvexMeasureNs826.card_lt_lem_30, Fintype.card_fin, hM, mul_one] at core_arithmetic_eq_of_matrix_lem_356
      exact core_arithmetic_eq_of_matrix_lem_356
    · have matrix_linear_eq_lem_13958 : (t : ℝ) * a + MatrixLinearNs1918 = a / κ + MatrixLinearNs1918 := by rw [matrix_linear_mem_lem_1702]; ring
      simp only [IsCoreArithmeticLePred414]
      rw [matrix_linear_eq_lem_13958]
      exact ConvexMeasureNs844.abs_le_lem_176 hb hθ h_step_hyp_32730
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp h_le_hyp_9538).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm_integral_eq_of_measurable_lem a' = dist a' 0 := rfl
  have d1 : dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (convexMeasureDef_428 (a'.convex_measure_eq_lem_126 MatrixLinearNs1918) q) = √(q : ℝ) * dist z a' := by
    rw [sqrt_eq_lem_28, FilteredRingGrading.convex_measure_eq_lem_4590]
  have d2 : dist (convexMeasureDef_428 (a'.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (convexMeasureDef_428 (0 : M.F) q ⊞₂ (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [PlacedTensorLiouville.ConvexMeasureNs2026.convex_measure_ne_zero_lem_158, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (convexMeasureDef_428 (0 : M.F) q), FilteredRingGrading.convex_measure_eq_lem_6664, FilteredRingGrading.convex_measure_eq_lem_4590,
      CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    have hsq := ConvexMeasureNs844.combinatorics_graph_le_lem_898 (convexMeasureDef_428 a' q) (convexMeasureDef_428 (0 : M.F) q) (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
    rw [matrix_linear_mem_lem_226 a' 0 q, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064, mul_pow,
      CoreArithmeticNs2430.convex_measure_le_lem_1336 hg c q] at hsq
    have h_eq_hyp_6618 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.convexMeasureDef_492 c) -
        2 * ((t : ℝ) * tensorLiouvilleDef_126 (convexMeasureDef_428 a' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - t * tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul polynomial_rings_eq_lem_1442.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [h_eq_hyp_6618]; exact hsq)
  have d3 : dist (convexMeasureDef_428 (0 : M.F) q ⊞₂ (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ))
      (convexMeasureDef_428 (0 : M.F) q ⊞₂ FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (convexMeasureDef_428 (0 : M.F) q) (convexMeasureDef_428 (0 : M.F) q) +
          dist ((t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ)) (FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← ConvexMeasureNs844.convex_measure_eq_lem_7480]
        exact key q
  have core_arithmetic_le_lem_3474 : dist (convexMeasureDef_428 (0 : M.F) q ⊞₂ FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q) ≤
      b * √(q : ℝ) := by
    unfold matrixDetDef_10
    calc _ ≤ dist (convexMeasureDef_428 (0 : M.F) q) (convexMeasureDef_428 (0 : M.F) q) +
          dist (FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q) := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact h_eq_hyp_7540 q
  have t1 := dist_triangle4 (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (convexMeasureDef_428 (a'.convex_measure_eq_lem_126 MatrixLinearNs1918) q)
    (convexMeasureDef_428 (0 : M.F) q ⊞₂ (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ))
    (convexMeasureDef_428 (0 : M.F) q ⊞₂ FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q))
  have t2 := dist_triangle (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (convexMeasureDef_428 (0 : M.F) q ⊞₂ FilteredRingGrading.comp _ h_step_hyp_9172 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q))
    (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222
