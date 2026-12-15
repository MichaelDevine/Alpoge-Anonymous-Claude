module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
open CoreArithmeticNs176

section Metric
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem convex_measure_eq_zero_lem_2 (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa [CoreArithmeticNs3666.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem convex_measure_eq_zero_lem_728 (x : X) : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg

theorem convex_measure_iff_lem_362 : norm_integral_eq_of_measurable_lem (0 : X) = 0 := dist_self _

theorem convex_measure_eq_lem_6884 (a : ℝ≥0) (x : X) : norm_integral_eq_of_measurable_lem (a • x) = a * norm_integral_eq_of_measurable_lem x := by
  simpa only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_zero_lem_2] using CoreArithmeticNs3666.tensor_liouville_eq_lem_858 a x (0 : X)

theorem convex_measure_eq_lem_500 (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, dist_comm, add_comm]

theorem convex_measure_eq_zero_lem_266 (x : X) : tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := by
  simp [CoreArithmeticNs3666.tensorLiouvilleDef_126]

theorem convex_measure_eq_zero_lem_128 (x : X) : tensorLiouvilleDef_126 x 0 = 0 := by
  simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]

theorem convex_measure_eq_zero_lem_578 (x : X) : tensorLiouvilleDef_126 0 x = 0 := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_zero_lem_128]

theorem abs_le_lem_16 (x y : X) : dist x y ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 x y := by
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126
  ring

theorem convex_measure_eq_lem_4748 {x y : X} (h : norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 ≤ 2 * tensorLiouvilleDef_126 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [abs_le_lem_16 x y, dist_nonneg (x := x) (y := y)])

theorem convex_measure_eq_zero_of_cont_lem : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, CoreArithmeticNs3666.abs_eq_fld])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem core_arithmetic_mem_lem_942 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) (a • y) = a ^ 2 * tensorLiouvilleDef_126 x y := by
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem convex_measure_eq_lem_5964 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • polynomial_rings_eq_lem_2166 x y t = polynomial_rings_eq_lem_2166 (a • x) (a • y) t := by
  apply convex_measure_eq_lem_4812 ht <;>
    simp [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, convex_measure_mem_lem_296 x y ht, convex_measure_eq_lem_434 x y ht, mul_left_comm]

theorem core_arithmetic_eq_lem_12436 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    polynomial_rings_eq_lem_2166 (a • x) (b • x) t = c • x := by
  symm
  apply convex_measure_eq_lem_4812 ht <;> rw [CoreArithmeticNs3666.abs_eq_fld, CoreArithmeticNs3666.abs_eq_fld, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem core_arithmetic_eq_lem_25250 (x : X) {t : ℝ≥0} (ht : t ≤ 1) : polynomial_rings_eq_lem_2166 0 x t = t • x := by
  simpa [CoreArithmeticNs3666.zero_smul'] using
    core_arithmetic_eq_lem_12436 x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem core_arithmetic_le_lem_6034 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (a • x) y := by
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [core_arithmetic_eq_lem_25250 x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at core_arithmetic_mem_lem_832
  rw [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.tensorLiouvilleDef_126, convex_measure_eq_lem_6884]
  unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
  nlinarith

theorem core_arithmetic_eq_lem_20086 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : tensorLiouvilleDef_126 (a • x) y = a * tensorLiouvilleDef_126 x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [CoreArithmeticNs3666.zero_smul', convex_measure_eq_zero_lem_578]
  have h := core_arithmetic_le_lem_6034 ha y (a • x)
  rw [core_arithmetic_mem_lem_942, convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [core_arithmetic_le_lem_6034 ha x y]

theorem convex_measure_eq_lem_1146 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) y = a * tensorLiouvilleDef_126 x y := by
  rcases le_total a 1 with h | h
  · exact core_arithmetic_eq_lem_20086 h x y
  have e := core_arithmetic_eq_lem_20086 (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem convex_measure_eq_lem_5064 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 x (a • y) = a * tensorLiouvilleDef_126 x y := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_1146, convex_measure_eq_lem_500]

theorem convex_measure_le_lem_1476 (a b : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) (b • y) = a * b * tensorLiouvilleDef_126 x y := by
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, mul_assoc]

theorem core_arithmetic_le_lem_6144 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem cont_eq_lem_76 (z : X) : IsConvexMeasureLePred68 (tensorLiouvilleDef_126 z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * tensorLiouvilleDef_126 z x + t * tensorLiouvilleDef_126 z y - tensorLiouvilleDef_126 z (polynomial_rings_eq_lem_2166 x y t)) ≤
      ((1 - t) * norm_integral_eq_of_measurable_lem x ^ 2 + t * norm_integral_eq_of_measurable_lem y ^ 2 - t * (1 - t) * dist x y ^ 2
        - norm_integral_eq_of_measurable_lem (polynomial_rings_eq_lem_2166 x y t) ^ 2) / 2 := fun T => by
    have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 x y (T • z) ht
    simp only [abs_le_lem_16 (T • z), convex_measure_eq_lem_1146] at core_arithmetic_mem_lem_832
    linarith
  linarith [core_arithmetic_le_lem_6144 key]

theorem core_arithmetic_eq_lem_1672 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    norm_integral_eq_of_measurable_lem (polynomial_rings_eq_lem_2166 x y t) ^ 2 =
      (1 - t) ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem y ^ 2 + 2 * t * (1 - t) * tensorLiouvilleDef_126 x y := by
  have mvpoly_poly_ideal_exists_lem_42 := convex_measure_le_lem_3406 x y (0 : X) ht
  simp only [dist_comm (0 : X), ← CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem.eq_1, abs_le_lem_16 x y] at mvpoly_poly_ideal_exists_lem_42
  have hp := cont_eq_lem_76 (polynomial_rings_eq_lem_2166 x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (cont_eq_lem_76 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (cont_eq_lem_76 y x y t ht) ht.1
  rw [convex_measure_eq_zero_lem_266] at hp hx hy
  rw [convex_measure_eq_lem_500 y x] at hy
  rw [convex_measure_eq_lem_500 (polynomial_rings_eq_lem_2166 x y t) x, convex_measure_eq_lem_500 (polynomial_rings_eq_lem_2166 x y t) y] at hp
  apply le_antisymm <;> nlinarith

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
