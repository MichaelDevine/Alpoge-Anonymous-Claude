module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem abs_le_lem_1830 (x x' z : X) : |tensorLiouvilleDef_126 x z - tensorLiouvilleDef_126 x' z| ≤ dist x x' * (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem x' + norm_integral_eq_of_measurable_lem z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have linear_recurrence_eq_lem_486 : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have linear_recurrence_eq_lem_500 : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : tensorLiouvilleDef_126 x z - tensorLiouvilleDef_126 x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]; ring
  obtain ⟨h_step_hyp_5050, h_step_hyp_15802⟩ := abs_le.mp linear_recurrence_eq_lem_486
  obtain ⟨h_step_hyp_62230, h_step_hyp_31816⟩ := abs_le.mp linear_recurrence_eq_lem_500
  have m1 := mul_le_mul_of_nonneg_left he hd
  have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [norm_integral_eq_of_measurable_lem]
  constructor <;> nlinarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072

end
