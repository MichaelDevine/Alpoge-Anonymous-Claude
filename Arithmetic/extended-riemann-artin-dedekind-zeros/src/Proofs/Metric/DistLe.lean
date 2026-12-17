module

public import Proofs.Measure.MeasureFilterDistDefs2

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_4249.aux_sym_10020

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem dist_le_lem_288 (x x' z : X) : |aux_sym_6129 x z - aux_sym_6129 x' z| ≤ dist x x' * (aux_sym_2804 x + aux_sym_2804 x' + aux_sym_2804 z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have aux_sym_5336 : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have aux_sym_5555 : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : aux_sym_6129 x z - aux_sym_6129 x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [aux_sym_6129, aux_sym_2804]; ring
  obtain ⟨h_step_4455, h_step_13942⟩ := abs_le.mp aux_sym_5336
  obtain ⟨h_step_55094, h_step_28064⟩ := abs_le.mp aux_sym_5555
  have m1 := mul_le_mul_of_nonneg_left he hd
  have aux_sym_1112 := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [aux_sym_2804]
  constructor <;> nlinarith

end aux_sym_10207.AuxNs3964.AuxNs6675

end
