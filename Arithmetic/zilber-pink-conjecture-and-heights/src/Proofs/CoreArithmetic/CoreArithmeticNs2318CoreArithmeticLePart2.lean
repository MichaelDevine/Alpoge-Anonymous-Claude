module

public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumLe418

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
open CoreArithmeticNs176

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_le_lem_2206 {K : Set X} (h : ConvexMeasureNs650 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    tensorLiouvilleDef_126 z (proj K z) = norm_integral_eq_of_measurable_lem (proj K z) ^ 2 ∧ ∀ u ∈ K, tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (proj K z) u := by
  obtain ⟨hp, core_arithmetic_eq_lem_15176⟩ := abelian_heights_mem_of_submodule_lem h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [CoreArithmeticNs3666.zero_smul'] using hs 0 p hp
  have a0 := core_arithmetic_eq_lem_15176 0 h0
  have a2 := core_arithmetic_eq_lem_15176 _ (hs 2 p hp)
  rw [abs_le_lem_16 z p, abs_le_lem_16 p 0, abs_le_lem_16 z 0] at a0
  simp only [convex_measure_iff_lem_362, convex_measure_eq_zero_lem_128] at a0
  rw [abs_le_lem_16 z p, abs_le_lem_16 p, abs_le_lem_16 z, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064,
    convex_measure_eq_zero_lem_266] at a2
  push_cast at a2
  have e : tensorLiouvilleDef_126 z p = norm_integral_eq_of_measurable_lem p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := core_arithmetic_eq_lem_15176 u hu
  rw [abs_le_lem_16 z p, abs_le_lem_16 p u, abs_le_lem_16 z u, e] at a
  linarith

omit [CoreArithmeticNs176 X] in
theorem sum_mem_lem_126 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      norm_integral_eq_of_measurable_lem u ^ 2 + ∑ i ∈ s, w i * norm_integral_eq_of_measurable_lem (x i) ^ 2 - 2 * ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * norm_integral_eq_of_measurable_lem u ^ 2 + w i * norm_integral_eq_of_measurable_lem (x i) ^ 2 - 2 * (w i * tensorLiouvilleDef_126 (x i) u) := fun i _ => by
    rw [abs_le_lem_16, convex_measure_eq_lem_500]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem sum_le_lem_246 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_750 s w x) u) ∧
      ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) (convexMeasureDef_750 s w x) = norm_integral_eq_of_measurable_lem (convexMeasureDef_750 s w x) ^ 2 := by
  set b := convexMeasureDef_750 s w x
  have core_arithmetic_eq_lem_15176 := fun z => sum_le_lem_1230 s w x h0 h1 z
  simp only [sum_mem_lem_126 s w x h1] at core_arithmetic_eq_lem_15176
  have a0 := core_arithmetic_eq_lem_15176 0
  have a2 := core_arithmetic_eq_lem_15176 ((2 : ℝ≥0) • b)
  simp only [convex_measure_eq_zero_lem_128, mul_zero, Finset.sum_const_zero, convex_measure_iff_lem_362] at a0
  have e2 : ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [convex_measure_eq_lem_5064]; push_cast; ring
  rw [e2, abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266] at a2
  rw [abs_le_lem_16, convex_measure_iff_lem_362, convex_measure_eq_zero_lem_578] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) b = norm_integral_eq_of_measurable_lem b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := core_arithmetic_eq_lem_15176 u
  rw [e, abs_le_lem_16, convex_measure_eq_lem_500 u b] at a
  linarith

theorem tendsto_eq_lem_568 (x n : X) : convexMeasureDef_398 (fun t : ℝ≥0 => t • x) n = tensorLiouvilleDef_126 x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => tensorLiouvilleDef_126 x n - norm_integral_eq_of_measurable_lem n ^ 2 / (2 * t)) atTop (𝓝 (tensorLiouvilleDef_126 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [CoreArithmeticNs3666.zero_smul']
  rw [abs_le_lem_16 n, dist_comm, ← norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 n x]
  field_simp
  ring

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
