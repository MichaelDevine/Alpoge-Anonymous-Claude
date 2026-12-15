module

public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLt
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666
open scoped NNReal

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

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_le_of_matrix_det_lem_6 (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ)) (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q) ≤ b * √(q : ℝ) := by
  rw [← convex_measure_eq_lem_7480 t (MatrixLinearNs1918 : ℝ) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)]
  unfold IsMvpolyPolyMvpolyLePred2
  have hd := FilteredRingGrading.integral_eq_lem_262 (fun a => (t : ℝ) * a + MatrixLinearNs1918) (IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ) (abs_le_lem_2178 t MatrixLinearNs1918)
    (abs_eq_lem_566 hκ b MatrixLinearNs1918 θ) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  have h_lt_hyp_1746 : (0 : ℝ) < b := by exact_mod_cast hb
  have key := FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_of_measurable_abs_lem (μ := (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).schemes_curves_eq_lem_2)
    (f := fun a => (t : ℝ) * a + MatrixLinearNs1918 - IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ a) h_lt_hyp_1746.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [FilteredRingGrading.convex_measure_eq_lem_3834, ConvexMeasureNs826.card_lt_lem_30, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [IsCoreArithmeticLtPred72]
    set y : ℝ := a / κ + MatrixLinearNs1918 + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have h_eq_hyp_8490 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 h_lt_hyp_1746.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 h_lt_hyp_1746
      rw [mul_add, e, mul_one] at this
      linarith
    have matrix_linear_eq_lem_13958 : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [matrix_linear_eq_lem_13958, abs_le]
    constructor <;> linarith

theorem integral_le_lem (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    (htop : ∀ x ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊤)
    (hbot : ∀ x > κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊥) {z : M.F} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) ≤
        √(q : ℝ) * (dist z a' + √(norm_integral_eq_of_measurable_lem a' ^ 2 + c.convexMeasureDef_492 c / κ ^ 2 - 2 * c.convex_measure_le_lem_46 g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have matrix_linear_mem_lem_1702 : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := norm_integral_eq_of_measurable_lem a' ^ 2 + c.convexMeasureDef_492 c / κ ^ 2 - 2 * c.convex_measure_le_lem_46 g a' / κ with hT
  set F : ℕ → ℝ := fun q => norm_integral_eq_of_measurable_lem a' ^ 2 + (t : ℝ) ^ 2 * c.convexMeasureDef_492 c -
    2 * (t : ℝ) * ((tensorLiouvilleDef_126 (convexMeasureDef_428 a' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) / q) with hF
  have h_le_hyp_9538 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (norm_integral_eq_of_measurable_lem a' ^ 2 + (t : ℝ) ^ 2 * c.convexMeasureDef_492 c) - 2 * (t : ℝ) * c.convex_measure_le_lem_46 g a' := by
      rw [hT, matrix_linear_mem_lem_1702]; ring
    rw [e1]
    refine (((CoreArithmeticNs2430.tendsto_eq_lem_384 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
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
    have hsq := combinatorics_graph_le_lem_898 (convexMeasureDef_428 a' q) (convexMeasureDef_428 (0 : M.F) q) (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
    rw [matrix_linear_mem_lem_226 a' 0 q, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064, mul_pow,
      CoreArithmeticNs2430.convex_measure_le_lem_1336 hg c q] at hsq
    have h_eq_hyp_6618 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.convexMeasureDef_492 c) -
        2 * ((t : ℝ) * tensorLiouvilleDef_126 (convexMeasureDef_428 a' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - t * tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul polynomial_rings_eq_lem_1442.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [h_eq_hyp_6618]; exact hsq)
  have d3 : dist (convexMeasureDef_428 (0 : M.F) q ⊞₂ (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ)) (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) ≤
      b * √(q : ℝ) := by
    unfold val_mem_lem
    calc _ ≤ dist (convexMeasureDef_428 (0 : M.F) q) (convexMeasureDef_428 (0 : M.F) q) +
          dist ((t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ)) (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q) := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact convex_measure_le_of_matrix_det_lem_6 hM c hg hκ hb hθ h_step_hyp_32730 t matrix_linear_mem_lem_1702 q
  have det_eq_lem_342 := dist_triangle4 (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (convexMeasureDef_428 (a'.convex_measure_eq_lem_126 MatrixLinearNs1918) q)
    (convexMeasureDef_428 (0 : M.F) q ⊞₂ (t • c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (MatrixLinearNs1918 : ℝ)) (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182
