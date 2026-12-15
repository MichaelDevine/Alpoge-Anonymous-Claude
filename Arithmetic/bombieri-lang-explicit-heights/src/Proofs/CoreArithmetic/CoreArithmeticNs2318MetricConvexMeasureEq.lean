module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLe

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
open CoreArithmeticNs176

section Metric
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem convex_measure_eq_zero_lem_2 (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem convex_measure_eq_zero_lem_728 (x : X) : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg

theorem convex_measure_iff_lem_362 : norm_integral_eq_of_measurable_lem (0 : X) = 0 := dist_self _

theorem convex_measure_eq_lem_6884 (a : ℝ≥0) (x : X) : norm_integral_eq_of_measurable_lem (a • x) = a * norm_integral_eq_of_measurable_lem x := by
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← tensor_liouville_eq_lem_858, convex_measure_eq_zero_lem_2]

theorem convex_measure_eq_lem_500 (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, dist_comm, add_comm]

theorem convex_measure_eq_zero_lem_266 (x : X) : tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := by simp [tensorLiouvilleDef_126]

theorem convex_measure_eq_zero_lem_128 (x : X) : tensorLiouvilleDef_126 x 0 = 0 := by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]

theorem convex_measure_eq_zero_lem_578 (x : X) : tensorLiouvilleDef_126 0 x = 0 := by rw [convex_measure_eq_lem_500, convex_measure_eq_zero_lem_128]

theorem abs_le_lem_16 (x y : X) : dist x y ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 x y := by rw [tensorLiouvilleDef_126]; ring

theorem convex_measure_eq_lem_4748 {x y : X} (h : norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 ≤ 2 * tensorLiouvilleDef_126 x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [abs_le_lem_16]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem convex_measure_eq_zero_of_cont_lem : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← tensor_liouville_eq_lem_858, ← abs_eq_fld]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem core_arithmetic_mem_lem_942 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) (a • y) = a ^ 2 * tensorLiouvilleDef_126 x y := by
  rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, tensor_liouville_eq_lem_858]; ring

end Metric

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem convex_measure_eq_lem_5964 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • polynomial_rings_eq_lem_2166 x y t = polynomial_rings_eq_lem_2166 (a • x) (a • y) t := by
  refine convex_measure_eq_lem_4812 ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [tensor_liouville_eq_lem_858, tensor_liouville_eq_lem_858, convex_measure_mem_lem_296 x y ht]; ring
  · rw [tensor_liouville_eq_lem_858, tensor_liouville_eq_lem_858, convex_measure_eq_lem_434 x y ht]; ring

theorem core_arithmetic_eq_lem_12436 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    polynomial_rings_eq_lem_2166 (a • x) (b • x) t = c • x := by
  refine (convex_measure_eq_lem_4812 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [abs_eq_fld, abs_eq_fld, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [abs_eq_fld, abs_eq_fld, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem core_arithmetic_eq_lem_25250 (x : X) {t : ℝ≥0} (ht : t ≤ 1) : polynomial_rings_eq_lem_2166 0 x t = t • x := by
  have := core_arithmetic_eq_lem_12436 x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem core_arithmetic_le_lem_6034 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (a • x) y := by
  have h := convex_measure_le_lem_3406 0 x y (t := a) ⟨a.2, ha⟩
  rw [core_arithmetic_eq_lem_25250 x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, convex_measure_eq_lem_6884]
  simp only [norm_integral_eq_of_measurable_lem]
  linarith

theorem core_arithmetic_eq_lem_20086 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : tensorLiouvilleDef_126 (a • x) y = a * tensorLiouvilleDef_126 x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', convex_measure_eq_zero_lem_578]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (core_arithmetic_le_lem_6034 ha x y)
  have h := core_arithmetic_le_lem_6034 ha y (a • x)
  rw [core_arithmetic_mem_lem_942, convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at h
  linarith

theorem convex_measure_eq_lem_1146 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) y = a * tensorLiouvilleDef_126 x y := by
  rcases le_total a 1 with ha | ha
  · exact core_arithmetic_eq_lem_20086 ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := core_arithmetic_eq_lem_20086 (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem convex_measure_eq_lem_5064 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 x (a • y) = a * tensorLiouvilleDef_126 x y := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_1146, convex_measure_eq_lem_500]

theorem convex_measure_le_lem_1476 (a b : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) (b • y) = a * b * tensorLiouvilleDef_126 x y := by
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, mul_assoc]

theorem core_arithmetic_le_lem_6144 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem cont_eq_lem_76 (z : X) : IsConvexMeasureLePred68 (tensorLiouvilleDef_126 z) := fun x y t ht => by
  refine sub_nonpos.1 (core_arithmetic_le_lem_6144 (C := ((1 - t) * norm_integral_eq_of_measurable_lem x ^ 2 + t * norm_integral_eq_of_measurable_lem y ^ 2 - t * (1 - t) * dist x y ^ 2
    - norm_integral_eq_of_measurable_lem (polynomial_rings_eq_lem_2166 x y t) ^ 2) / 2) fun T => ?_)
  have h := convex_measure_le_lem_3406 x y (T • z) ht
  simp only [abs_le_lem_16 (T • z), convex_measure_eq_lem_1146] at h
  linarith

theorem core_arithmetic_eq_lem_1672 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    norm_integral_eq_of_measurable_lem (polynomial_rings_eq_lem_2166 x y t) ^ 2 = (1 - t) ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem y ^ 2 + 2 * t * (1 - t) * tensorLiouvilleDef_126 x y := by
  have hxy := abs_le_lem_16 x y
  apply le_antisymm
  · have h := convex_measure_le_lem_3406 x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [norm_integral_eq_of_measurable_lem] at h ⊢
    linarith
  · have h₁ := cont_eq_lem_76 x x y t ht
    have h₂ := abs_le_lem_16 x (polynomial_rings_eq_lem_2166 x y t)
    rw [convex_measure_mem_lem_296 x y ht, mul_pow, hxy] at h₂
    rw [convex_measure_eq_zero_lem_266] at h₁
    linarith

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
