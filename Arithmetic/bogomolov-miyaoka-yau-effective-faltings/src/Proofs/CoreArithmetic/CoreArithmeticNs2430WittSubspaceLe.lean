import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceNs796

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville CoreArithmeticNs3666

namespace CoreArithmeticNs610

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem witt_subspace_le_lem_302 {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_step_hyp_52662 : (c + 2) * norm_integral_eq_of_measurable_lem z ^ 2 - κ ≤ tensorLiouvilleDef_126 h z)
    (h_le_hyp_3440 : dist h V ≤ c * norm_integral_eq_of_measurable_lem z) (hzV : tensorLiouvilleDef_126 z V = 2 * norm_integral_eq_of_measurable_lem z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := convex_measure_le_lem_3684 h (c • z) V
  rw [convex_measure_eq_lem_5064] at hy
  have hn := convex_measure_le_lem_3988 (c • z) V
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm_integral_eq_of_measurable_lem z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_le_hyp_3440 2
  rw [abs_le_lem_16] at hsq
  have hd := abs_le_lem_16 h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem witt_subspace_eq_lem_3156 {z V : X} {κ : ℝ} (h_exp_le_hyp_62 : tensorLiouvilleDef_126 V V + 4 * norm_integral_eq_of_measurable_lem z ^ 2 - 4 * tensorLiouvilleDef_126 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := abs_le_lem_16 V ((2 : ℝ≥0) • z)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_le_hyp_62]
  ring_nf

theorem witt_subspace_le_lem_46 (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← convex_measure_mem_lem_142 c 2 z]
  simpa using convex_measure_eq_lem_7224 (c • z) V (c • z) ((2 : ℝ≥0) • z)

end CoreArithmeticNs610

theorem core_arithmetic_le_lem_2648 : CoreArithmeticNs610 := by
  intro p _ _ W h z V c κ h_step_hyp_52662 h_le_hyp_3440 hzV h_exp_le_hyp_62
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (CoreArithmeticNs610.witt_subspace_le_lem_302 h_step_hyp_52662 h_le_hyp_3440 hzV) (CoreArithmeticNs610.witt_subspace_le_lem_46 z V c)
    _ = √(2 * κ) := by rw [zero_add, CoreArithmeticNs610.witt_subspace_eq_lem_3156 h_exp_le_hyp_62]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
