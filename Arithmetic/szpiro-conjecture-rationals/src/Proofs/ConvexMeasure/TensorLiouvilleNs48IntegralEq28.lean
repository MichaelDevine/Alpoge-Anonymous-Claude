module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

instance (x y : M.F) : IsFiniteMeasure (convexMeasureDef_448 x y) := by unfold convexMeasureDef_448; infer_instance

theorem integral_eq_lem_28 (x y : M.F) : MemLp (fun t : ℝ => t) 2 (convexMeasureDef_448 x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((FilteredRingGrading.convex_measure_eq_lem_2558 x y).sub (FilteredRingGrading.convex_measure_eq_lem_464 x y))

theorem integral_eq_lem_224 (x y : M.F) : ∫ t, t ^ 2 ∂convexMeasureDef_448 x y = dist x y ^ 2 := by
  rw [FilteredRingGrading.integral_eq_lem_174, convexMeasureDef_448, integral_map (by fun_prop) (by fun_prop)]

theorem integrable_measurable_abs_eq_lem (x y : M.F) : (convexMeasureDef_448 x y).real Set.univ = M.mass_2 := by
  rw [convexMeasureDef_448, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, FilteredRingGrading.measurable_eq_lem_174]
  rfl

theorem integrable_abs_eq_lem {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendsto_eq_lem_94 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem abs_integral_le_lem_18 (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂convexMeasureDef_448 x y) + 2 * A ^ 2 * M.mass_2 := by
  have int := integrable_abs_eq_lem (integral_eq_lem_28 x y) A
  rw [← integral_eq_lem_224, ← integrable_measurable_abs_eq_lem x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (integral_eq_lem_28 x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem convex_measure_eq_lem_2582 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (V x : X) :
    tensorLiouvilleDef_126 V (x ⊞₂ V) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V V := by
  have h₁ := abs_le_lem_16 V (V ⊞₂ x)
  rw [convex_measure_le_lem_3588, convex_measure_le_lem_3988] at h₁
  rw [convex_measure_eq_lem_5090, convex_measure_eq_zero_lem_266]
  linarith

theorem convex_measure_le_lem_1088 (V x y : M.F) (t : ℝ≥0) : convexMeasureDef_746 V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem convex_measure_le_lem_2980 (V x y : M.F) : convexMeasureDef_746 V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using convex_measure_le_lem_1088 V x y 1

theorem convex_measure_eq_lem_342 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') : convexMeasureDef_746 V u u' = dist u u' := by
  simp only [convexMeasureDef_746, convex_measure_eq_lem_4656 V u u' h, ciInf_const]

theorem convex_measure_eq_lem_6494 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    convexMeasureDef_746 V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← convex_measure_eq_zero_lem_602, one_smul]
  simp only [convexMeasureDef_746, shift, convex_measure_eq_lem_4656 V u u' h, ciInf_const]

theorem convex_measure_eq_lem_7274 (V x : M.F) : convexMeasureDef_746 V x V = dist x V := convex_measure_eq_lem_342 (convex_measure_eq_lem_2582 V x)

theorem convex_measure_le_lem_3438 (V u : M.F) : convexMeasureDef_448 (u ⊞₂ V) V = convexMeasureDef_448 u 0 := by
  simpa only [convex_measure_eq_lem_2438] using convex_measure_eq_lem_5168 V u 0 (by simp)

theorem convex_measure_le_lem_888 (V x u : M.F) :
    tensorLiouvilleDef_126 x u - tensorLiouvilleDef_126 V u ≤ (dist x V ^ 2 + norm_integral_eq_of_measurable_lem u ^ 2 - convexMeasureDef_746 V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (convex_measure_le_lem_3508 V x (u ⊞₂ V)) (convex_measure_le_lem_3152 V x (u ⊞₂ V)) 2
  rw [abs_le_lem_16, convex_measure_le_lem_3988] at h₁
  have h₂ := convex_measure_le_lem_3684 x u V
  rw [abs_le_lem_16, convex_measure_eq_lem_500 V u]
  linarith

theorem convex_measure_eq_lem_720 {V x y z : M.F} (h : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := convex_measure_eq_lem_4656 V z V (convex_measure_eq_lem_2582 V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using convex_measure_mem_lem_142 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ V, h, abs_le_lem_16, abs_le_lem_16, abs_le_lem_16,
    convex_measure_eq_lem_500 x V, convex_measure_eq_lem_500 y V]
  push_cast
  ring

theorem convex_measure_le_lem_1820 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : convexMeasureDef_746 V z x ≤ dist y V := by
  refine (convex_measure_le_lem_2980 V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using convex_measure_eq_lem_7224 x y x V

end PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
