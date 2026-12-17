import Proofs.NumberField.NumberFieldPlaceFinrank22

namespace aux_sym_5167.F
open NumberField

theorem log_le_of_number_field_lem_9 (hL : aux_decl_646) (F : Type) [Field F] [NumberField F] (y : F) :
    aux_sym_4157.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ aux_sym_4157.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem aux_lem_32865 : auxDef_9784 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have h_step_31730 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, h_step_53363⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : aux_sym_4157.ht Y ≤ aux_sym_4157.ht X + 3 * Real.log 2 := h_step_53363 ▸ log_le_of_number_field_lem_9 hL F X
  have h_step_3403 : aux_sym_18 X = -(Y ^ 2) + 1 := by
    rw [h_step_53363]; simp only [aux_sym_18]; field_simp; ring
  have h_step_33477 : Y ^ 2 = -(aux_sym_18 X) + 1 := by rw [h_step_3403]; ring
  have h_step_40752 : Y + 1 = 2 * (X + 1)⁻¹ := by rw [h_step_53363]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [h_step_40752]; field_simp; ring
  have h_step_53387 : aux_sym_4157.ht X ≤ aux_sym_4157.ht Y + 3 * Real.log 2 := hXY ▸ log_le_of_number_field_lem_9 hL F Y
  have S := (hL F Y).2.2.2.1
  have aux_sym_4540 := (hL F (-(Y ^ 2))).1
  have aux_sym_9513 := (hL F (Y ^ 2)).2.2.2.2
  have aux_sym_9435 := (hL F (-(aux_sym_18 X))).1
  have aux_sym_5670 := (hL F (aux_sym_18 X)).2.2.2.2
  rw [← h_step_3403] at aux_sym_4540
  rw [← h_step_33477] at aux_sym_9435
  constructor <;> linarith

end aux_sym_5167.F
