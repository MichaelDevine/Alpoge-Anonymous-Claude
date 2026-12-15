module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2

import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem convex_measure_le_lem_3694 (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem abs_le_lem_2298 (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem convex_measure_eq_lem_4718 (a b : M.F) : dist a b ^ 2 = norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem b ^ 2 - 2 * tensorLiouvilleDef_126 a b := by
  unfold tensorLiouvilleDef_126; ring

instance (x y : M.F) : IsFiniteMeasure (convexMeasureDef_448 x y) := by unfold convexMeasureDef_448; infer_instance

theorem integral_eq_lem_28 (x y : M.F) : MemLp (fun t : ℝ => t) 2 (convexMeasureDef_448 x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((FilteredRingGrading.convex_measure_eq_lem_2558 x y).sub (FilteredRingGrading.convex_measure_eq_lem_464 x y))

theorem integral_eq_lem_224 (x y : M.F) : ∫ t, t ^ 2 ∂convexMeasureDef_448 x y = dist x y ^ 2 := by
  rw [convexMeasureDef_448, integral_map (by fun_prop) (by fun_prop), FilteredRingGrading.integral_eq_lem_174]

theorem integrable_measurable_abs_eq_lem (x y : M.F) : (convexMeasureDef_448 x y).real Set.univ = M.mass_2 := by
  rw [convexMeasureDef_448, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, FilteredRingGrading.measurable_eq_lem_174]; rfl

theorem integrable_abs_eq_lem {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact convex_measure_le_lem_3694 t A)

theorem tendsto_eq_lem_94 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem abs_integral_le_lem_18 (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂convexMeasureDef_448 x y) + 2 * A ^ 2 * M.mass_2 := by
  have hint := integrable_abs_eq_lem (integral_eq_lem_28 x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (integral_eq_lem_28 x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => abs_le_lem_2298 t A
  simp only [Pi.add_apply] at this
  rw [integral_eq_lem_224, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, integrable_measurable_abs_eq_lem] at this; linarith

theorem convex_measure_eq_lem_2582 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (V x : X) :
    tensorLiouvilleDef_126 V (x ⊞₂ V) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V V := by
  rw [convex_measure_eq_lem_5090 x V]; unfold tensorLiouvilleDef_126; rw [convex_measure_le_lem_3588, convex_measure_le_lem_3988, dist_self]; unfold tensorLiouvilleDef_126; ring

theorem convex_measure_le_lem_1088 (V x y : M.F) (t : ℝ≥0) : convexMeasureDef_746 V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem convex_measure_le_lem_2980 (V x y : M.F) : convexMeasureDef_746 V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using convex_measure_le_lem_1088 V x y 1

theorem convex_measure_eq_lem_342 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    convexMeasureDef_746 V u u' = dist u u' := by
  unfold convexMeasureDef_746; simp_rw [ConvexMeasureNs826.tensor_liouville_eq_lem_138 h]; exact ciInf_const

theorem convex_measure_eq_lem_6494 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    convexMeasureDef_746 V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold convexMeasureDef_746
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using convex_measure_eq_zero_lem_602 w V 1 t, ConvexMeasureNs826.tensor_liouville_eq_lem_138 h]
  exact ciInf_const

theorem convex_measure_eq_lem_7274 (V x : M.F) : convexMeasureDef_746 V x V = dist x V := convex_measure_eq_lem_342 (convex_measure_eq_lem_2582 V x)

theorem convex_measure_le_lem_3438 (V u : M.F) : convexMeasureDef_448 (u ⊞₂ V) V = convexMeasureDef_448 u 0 := by
  have h0 : FilteredRingGrading.complex_analytic_eq_lem_698 u (0 : M.F) = (FilteredRingGrading.schemes_curves_eq_lem_2 u).map (fun a => (a, (0 : ℝ))) :=
    ConvexMeasureNs914.convex_measure_eq_of_measurable_lem_20 measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  unfold convexMeasureDef_448
  rw [convex_measure_eq_lem_5090 u V, FilteredRingGrading.measurable_tendsto_mono_eq_lem V (V ⊞₂ u), FilteredRingGrading.measurable_eq_lem_184, h0, ← FilteredRingGrading.convex_measure_eq_lem_2862 V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem convex_measure_le_lem_888 (V x u : M.F) :
    tensorLiouvilleDef_126 x u - tensorLiouvilleDef_126 V u ≤ (dist x V ^ 2 + norm_integral_eq_of_measurable_lem u ^ 2 - convexMeasureDef_746 V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (convex_measure_le_lem_3508 V x (u ⊞₂ V)) (convex_measure_le_lem_3152 V x (u ⊞₂ V)) 2
  linarith [convex_measure_eq_lem_4718 x (u ⊞₂ V), convex_measure_eq_lem_4718 x V, convex_measure_le_lem_3988 u V, CoreArithmeticNs3666.convex_measure_le_lem_3684 x u V, convex_measure_eq_lem_500 V u]

theorem convex_measure_eq_lem_720 {V x y z : M.F} (h : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := ConvexMeasureNs826.tensor_liouville_eq_lem_138 (convex_measure_eq_lem_2582 V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using convex_measure_mem_lem_142 (1 : ℝ≥0) 1 V] at h1
  rw [← h1, convex_measure_eq_lem_4718, convex_measure_eq_lem_4718 x V, convex_measure_eq_lem_4718 y V, convex_measure_eq_lem_4718 x y, convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266 ((2 : ℝ≥0) • V), convex_measure_le_lem_1476,
    convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 (x ⊞₂ y) V, h, convex_measure_eq_lem_500 x V, convex_measure_eq_lem_500 y V]
  push_cast; ring

theorem convex_measure_le_lem_1820 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : convexMeasureDef_746 V z x ≤ dist y V :=
  (convex_measure_le_lem_2980 V z x).trans (by rw [← e]; simpa using convex_measure_eq_lem_7224 x y x V)

end PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
