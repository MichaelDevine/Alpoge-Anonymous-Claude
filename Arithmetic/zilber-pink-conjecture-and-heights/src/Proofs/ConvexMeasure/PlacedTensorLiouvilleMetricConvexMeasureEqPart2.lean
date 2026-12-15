module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumLe418
import Proofs.CoreArithmetic.CoreArithmeticNs2318CoreArithmeticLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3666
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
section Metric
omit [CoreArithmeticNs176 X]
theorem convex_measure_eq_zero_lem (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  CoreArithmeticNs3666.tensor_liouville_eq_lem_858 a x y
@[simp] theorem convex_measure_eq_zero_lem_22 (x : X) : (0 : ℝ≥0) • x = 0 := CoreArithmeticNs3666.zero_smul' x
@[simp] theorem convex_measure_eq_zero_lem_2 (a : ℝ≥0) : a • (0 : X) = 0 := CoreArithmeticNs2318.convex_measure_eq_zero_lem_2 a
theorem convex_measure_eq_zero_lem_728 (x : X) : 0 ≤ norm_integral_eq_of_measurable_lem x := CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 x
@[simp] theorem convex_measure_iff_lem_362 : norm_integral_eq_of_measurable_lem (0 : X) = 0 := CoreArithmeticNs2318.convex_measure_iff_lem_362
theorem convex_measure_iff_lem_82 {x : X} : norm_integral_eq_of_measurable_lem x = 0 ↔ x = 0 := dist_eq_zero
theorem convex_measure_eq_lem_6884 (a : ℝ≥0) (x : X) : norm_integral_eq_of_measurable_lem (a • x) = a * norm_integral_eq_of_measurable_lem x := CoreArithmeticNs2318.convex_measure_eq_lem_6884 a x
theorem convex_measure_eq_lem_500 (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := CoreArithmeticNs2318.convex_measure_eq_lem_500 x y
theorem convex_measure_eq_zero_lem_266 (x : X) : tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := CoreArithmeticNs2318.convex_measure_eq_zero_lem_266 x
@[simp] theorem convex_measure_eq_zero_lem_128 (x : X) : tensorLiouvilleDef_126 x 0 = 0 := CoreArithmeticNs2318.convex_measure_eq_zero_lem_128 x
@[simp] theorem convex_measure_eq_zero_lem_578 (x : X) : tensorLiouvilleDef_126 0 x = 0 := CoreArithmeticNs2318.convex_measure_eq_zero_lem_578 x
theorem abs_le_lem_16 (x y : X) : dist x y ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 x y :=
  CoreArithmeticNs2318.abs_le_lem_16 x y
theorem abs_le_lem_606 (x y : X) : |tensorLiouvilleDef_126 x y| ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem cont_eq_lem_206 : Continuous fun p : X × X => tensorLiouvilleDef_126 p.1 p.2 := by
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  fun_prop
theorem convex_measure_eq_zero_of_cont_lem : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := CoreArithmeticNs2318.convex_measure_eq_zero_of_cont_lem
theorem convex_measure_eq_lem_5552 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs3666 Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : tensorLiouvilleDef_126 (f x) (f y) = tensorLiouvilleDef_126 x y := by
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  rw [← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq]
end Metric
theorem convex_measure_le_lem_1476 (a b : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) (b • y) = a * b * tensorLiouvilleDef_126 x y :=
  CoreArithmeticNs2318.convex_measure_le_lem_1476 a b x y
theorem convex_measure_le_lem_3684 (z x y : X) : tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y ≤ tensorLiouvilleDef_126 z (x ⊞₂ y) := CoreArithmeticNs2318.convex_measure_le_lem_3684 z x y
theorem convex_measure_le_lem_3988 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 + 2 * tensorLiouvilleDef_126 x y :=
  CoreArithmeticNs2318.convex_measure_le_lem_3988 x y
theorem convex_measure_eq_lem_7224 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' :=
  CoreArithmeticNs2318.convex_measure_eq_lem_7224 x y x' y'
theorem convex_measure_le_lem_3588 (x y : X) : dist x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem y := CoreArithmeticNs2318.convex_measure_le_lem_3588 x y
theorem convex_measure_le_lem_486 (x x' y y' : X) : tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y - tensorLiouvilleDef_126 x y' + tensorLiouvilleDef_126 x' y' ≤ dist x x' * dist y y' :=
  CoreArithmeticNs2318.convex_measure_le_lem_486 x x' y y'
theorem CoreArithmeticNs488.convex_measure_eq_lem_18 {K : Set X} (h : CoreArithmeticNs488 K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := CoreArithmeticNs2318.core_arithmetic_eq_lem_21678 h hx hy hz
theorem convex_measure_eq_lem_5090 (x y : X) : x ⊞₂ y = y ⊞₂ x := CoreArithmeticNs2318.convex_measure_eq_lem_5090 x y
@[simp] theorem convex_measure_eq_lem_2852 (x : X) : x ⊞₂ 0 = x := CoreArithmeticNs2318.convex_measure_eq_lem_2852 x
@[simp] theorem convex_measure_eq_lem_2438 (x : X) : 0 ⊞₂ x = x := by rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]
theorem convex_measure_eq_lem_5054 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := CoreArithmeticNs2318.convex_measure_eq_lem_5054 a x y
theorem convex_measure_mem_lem_142 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x :=
  CoreArithmeticNs2318.convex_measure_mem_lem_142 a b x
theorem convex_measure_eq_lem_5964 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • CoreArithmeticNs176.polynomial_rings_eq_lem_2166 x y t = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (a • x) (a • y) t := CoreArithmeticNs2318.convex_measure_eq_lem_5964 a x y ht
theorem convex_measure_eq_lem_7098 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    CoreArithmeticNs176.polynomial_rings_eq_lem_2166 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := CoreArithmeticNs2318.convex_measure_eq_lem_7098 x y ht
theorem convex_measure_le_lem_1232 (x y : X) : CoreArithmeticNs176.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  show _ = (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • _)
  norm_num [smul_smul]
theorem convex_measure_le_lem_66 (x y y' : X) : tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y' ≤ norm_integral_eq_of_measurable_lem x * dist y y' := by
  simpa [norm_integral_eq_of_measurable_lem] using convex_measure_le_lem_486 x 0 y y'
theorem abs_le_lem_896 (x y y' : X) : |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y'| ≤ norm_integral_eq_of_measurable_lem x * dist y y' :=
  abs_sub_le_iff.mpr ⟨convex_measure_le_lem_66 x y y', dist_comm y y' ▸ convex_measure_le_lem_66 x y' y⟩
theorem convex_measure_eq_lem_1146 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 (a • x) y = a * tensorLiouvilleDef_126 x y :=
  CoreArithmeticNs2318.convex_measure_eq_lem_1146 a x y
theorem convex_measure_eq_lem_5064 (a : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 x (a • y) = a * tensorLiouvilleDef_126 x y :=
  CoreArithmeticNs2318.convex_measure_eq_lem_5064 a x y
theorem cont_eq_lem_76 (z : X) : CoreArithmeticNs176.IsConvexMeasureLePred68 (tensorLiouvilleDef_126 z) := CoreArithmeticNs2318.cont_eq_lem_76 z
theorem convex_measure_le_of_cont_lem_2 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := CoreArithmeticNs2318.convex_measure_le_of_cont_lem_2
theorem convex_measure_eq_lem_7478 {w x y : X} (h : norm_integral_eq_of_measurable_lem w ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ y)) (h' : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ tensorLiouvilleDef_126 w x + tensorLiouvilleDef_126 w y) :
    w = x ⊞₂ y := CoreArithmeticNs2318.convex_measure_eq_lem_7478 h h'

theorem convex_measure_eq_lem_1658 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := CoreArithmeticNs176.tendsto_le_lem_12 x y x
  have hy := CoreArithmeticNs176.tendsto_le_lem_12 x y y
  have hp := CoreArithmeticNs176.tendsto_le_lem_12 (f x) (f y) (f (CoreArithmeticNs176.mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (CoreArithmeticNs176.mid x y) x) 2
  have sqrtNormIntegralDef := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (CoreArithmeticNs176.mid x y) y) 2
  simp [h, dist_comm (CoreArithmeticNs176.mid x y), dist_comm y x] at l1 sqrtNormIntegralDef hx hy hp
  have hm : f (CoreArithmeticNs176.mid x y) = CoreArithmeticNs176.mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem convex_measure_prop_lem_108 {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : CoreArithmeticNs176.ConvexMeasureNs668 K := fun x hx y hy t ht => by
  rw [convex_measure_eq_lem_7098 x y ht]
  exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem convex_measure_mem_lem_386 {K : Set X} (h : CoreArithmeticNs176.ConvexMeasureNs668 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K :=
  hs 2 _ (h x hx y hy _ CoreArithmeticNs2318.abelian_heights_iff_lem_62)
theorem core_arithmetic_le_lem_2206 {K : Set X} (h : CoreArithmeticNs176.ConvexMeasureNs650 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    tensorLiouvilleDef_126 z (CoreArithmeticNs176.proj K z) = norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.proj K z) ^ 2 ∧
      ∀ u ∈ K, tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (CoreArithmeticNs176.proj K z) u :=
  CoreArithmeticNs2318.core_arithmetic_le_lem_2206 h hs z
theorem sum_le_lem_246 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) u ≤ tensorLiouvilleDef_126 (CoreArithmeticNs176.convexMeasureDef_750 s w x) u) ∧
      ∑ i ∈ s, w i * tensorLiouvilleDef_126 (x i) (CoreArithmeticNs176.convexMeasureDef_750 s w x) = norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.convexMeasureDef_750 s w x) ^ 2 :=
  CoreArithmeticNs2318.sum_le_lem_246 s w x h0 h1
theorem sum_le_lem_972 (x : ℕ → X) (n : ℕ) :
    CoreArithmeticNs176.IsAbsPropPred60 x n = ((n : ℝ≥0) + 1)⁻¹ • abs_eq_zero_lem_246 x (n + 1) :=
  CoreArithmeticNs2318.sum_le_lem_972 x n
theorem sum_le_lem_286 (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, tensorLiouvilleDef_126 z (x i) ≤ tensorLiouvilleDef_126 z (abs_eq_zero_lem_246 x n) :=
  CoreArithmeticNs2318.sum_le_lem_286 z x n
theorem convex_measure_eq_lem_4816 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  CoreArithmeticNs2318.convex_measure_eq_lem_4816 V x y
theorem convex_measure_eq_lem_4008 (x : X) : CoreArithmeticNs176.CoreArithmeticNs1718 (fun t : ℝ≥0 => t • x) (norm_integral_eq_of_measurable_lem x) := fun s t =>
  (CoreArithmeticNs3666.abs_eq_fld s t x).trans (mul_comm _ _)
theorem tendsto_eq_lem_568 (x n : X) : CoreArithmeticNs176.convexMeasureDef_398 (fun t : ℝ≥0 => t • x) n = tensorLiouvilleDef_126 x n :=
  CoreArithmeticNs2318.tendsto_eq_lem_568 x n
end CoreArithmeticNs3666

end PlacedTensorLiouville
