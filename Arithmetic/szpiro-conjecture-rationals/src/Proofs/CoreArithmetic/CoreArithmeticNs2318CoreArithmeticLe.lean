module

public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIff
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart7

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
open CoreArithmeticNs176

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_le_lem_2206 {K : Set X} (h : ConvexMeasureNs650 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    tensorLiouvilleDef_126 z (proj K z) = norm_integral_eq_of_measurable_lem (proj K z) ^ 2 ∧ ∀ u ∈ K, tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (proj K z) u := by
  have key : ∀ u ∈ K, norm_integral_eq_of_measurable_lem (proj K z) ^ 2 + tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 z (proj K z) + tensorLiouvilleDef_126 (proj K z) u := fun u hu => by
    have := (abelian_heights_mem_of_submodule_lem h z).2 u hu
    simp only [abs_le_lem_16] at this
    linarith
  have h₀ := key _ (hs 0 _ (abelian_heights_mem_of_submodule_lem_2 h z))
  have h₂ := key _ (hs 2 _ (abelian_heights_mem_of_submodule_lem_2 h z))
  simp only [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [CoreArithmeticNs176 X] in
theorem sum_mem_lem_126 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      norm_integral_eq_of_measurable_lem u ^ 2 + ∑ i ∈ s, w i * norm_integral_eq_of_measurable_lem (x i) ^ 2 - 2 * ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) u := by
  rw [← one_mul (norm_integral_eq_of_measurable_lem u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_le_lem_16, convex_measure_eq_lem_500]; ring

theorem sum_le_lem_246 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_750 s w x) u) ∧
      ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) (convexMeasureDef_750 s w x) = norm_integral_eq_of_measurable_lem (convexMeasureDef_750 s w x) ^ 2 := by
  have key : ∀ u, norm_integral_eq_of_measurable_lem (convexMeasureDef_750 s w x) ^ 2 + ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) u ≤
      ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) (convexMeasureDef_750 s w x) + tensorLiouvilleDef_126 (convexMeasureDef_750 s w x) u := fun u => by
    have := sum_le_lem_1230 s w x h0 h1 u
    rw [sum_mem_lem_126 s w x h1, sum_mem_lem_126 s w x h1, abs_le_lem_16, convex_measure_eq_lem_500 u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) (a • convexMeasureDef_750 s w x) = a * ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) (convexMeasureDef_750 s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [convex_measure_eq_lem_5064]; ring
  have h₀ := key ((0 : ℝ≥0) • convexMeasureDef_750 s w x)
  have h₂ := key ((2 : ℝ≥0) • convexMeasureDef_750 s w x)
  rw [hsum, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem tendsto_eq_lem_568 (x n : X) : convexMeasureDef_398 (fun t : ℝ≥0 => t • x) n = tensorLiouvilleDef_126 x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => tensorLiouvilleDef_126 x n - norm_integral_eq_of_measurable_lem n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (tensorLiouvilleDef_126 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [abs_le_lem_16, zero_smul', convex_measure_iff_lem_362, convex_measure_eq_zero_lem_578, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 n x]
  field_simp
  ring

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
