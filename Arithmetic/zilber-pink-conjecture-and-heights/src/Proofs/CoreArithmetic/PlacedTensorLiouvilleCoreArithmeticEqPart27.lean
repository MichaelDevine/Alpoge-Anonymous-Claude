module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace CoreArithmeticNs3666
variable {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
open CoreArithmeticNs176

theorem core_arithmetic_eq_lem_8704 (z x y : X) : tensorLiouvilleDef_126 z (mid x y) = tensorLiouvilleDef_126 z (x ⊞₂ y) / 2 := by
  rw [convex_measure_le_lem_1232, convex_measure_eq_lem_5064]; push_cast; ring

theorem core_arithmetic_eq_lem_1054 (x y : X) :
    norm_integral_eq_of_measurable_lem (mid x y) ^ 2 = (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [convex_measure_le_lem_1232, convex_measure_eq_lem_6884, mul_pow, convex_measure_le_lem_3988, abs_le_lem_16]; push_cast; ring

theorem core_arithmetic_mem_lem_1168 {z x y : X} (e : tensorLiouvilleDef_126 z (x ⊞₂ y) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have core_arithmetic_mem_lem_832 : dist z (polynomial_rings_eq_lem_2166 x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := core_arithmetic_eq_lem_8704 z x y
    rw [e] at h1
    have h2 := core_arithmetic_eq_lem_1054 x y
    simp only [tensorLiouvilleDef_126] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := convex_measure_eq_lem_5480 (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ core_arithmetic_mem_lem_832
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (polynomial_rings_eq_lem_2166 z x (1 / 2)) (polynomial_rings_eq_lem_2166 z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_le_lem_252 x z, convex_measure_le_lem_252 y z, hm']; push_cast; ring

end CoreArithmeticNs3666

end PlacedTensorLiouville
