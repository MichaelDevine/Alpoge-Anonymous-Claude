import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldFinrankIdeal23
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open NumberField

theorem log_le_of_number_field_lem_4 (F : Type) [Field F] [NumberField F] (y : F) :
    aux_sym_4157.ht (y + 1) ≤ aux_sym_4157.ht y + Real.log 2 ∧ aux_sym_4157.ht (2 * y) ≤ aux_sym_4157.ht y + Real.log 2 ∧
      aux_sym_4157.ht y⁻¹ = aux_sym_4157.ht y ∧ aux_sym_4157.ht (y ^ 2) = 2 * aux_sym_4157.ht y ∧
      aux_sym_4157.ht (-y) = aux_sym_4157.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have aux_sym_8248 : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, aux_sym_8248] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, aux_sym_8248] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold aux_sym_4157.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem log_le_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (y : F) :
    aux_sym_4157.ht (2 * (1 + y)⁻¹ - 1) ≤ aux_sym_4157.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := log_le_of_number_field_lem_4 F y
  obtain ⟨-, -, B, -, -⟩ := log_le_of_number_field_lem_4 F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := log_le_of_number_field_lem_4 F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := log_le_of_number_field_lem_4 F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := log_le_of_number_field_lem_4 F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := log_le_of_number_field_lem_4 F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc aux_sym_4157.ht (2 * (1 + y)⁻¹ - 1) = aux_sym_4157.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ aux_sym_4157.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ aux_sym_4157.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ aux_sym_4157.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = aux_sym_4157.ht y + 3 * Real.log 2 := by ring

theorem le_of_number_field_lem_94 {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * aux_sym_4157.ht X - 5 ≤ aux_sym_4157.ht (auxDef_10936 X) ∧ aux_sym_4157.ht (auxDef_10936 X) ≤ 2 * aux_sym_4157.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have aux_sym_5417 : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with h_step_47949
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [h_step_47949, add_sub_cancel]
    field_simp
    ring
  have h_step_3403 : auxDef_10936 X = -(Y ^ 2) + 1 := by
    rw [auxDef_10936, h_step_47949]
    field_simp
    ring
  have hY := log_le_of_number_field_lem_2 Y
  rw [hXY] at hY
  have hX' := log_le_of_number_field_lem_2 X
  rw [← h_step_47949] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := log_le_of_number_field_lem_4 F Y
  obtain ⟨aux_sym_4540, -, -, -, -⟩ := log_le_of_number_field_lem_4 F (-(Y ^ 2))
  obtain ⟨-, -, -, -, aux_sym_9513⟩ := log_le_of_number_field_lem_4 F (Y ^ 2)
  obtain ⟨aux_sym_9435, -, -, -, -⟩ := log_le_of_number_field_lem_4 F (-auxDef_10936 X)
  obtain ⟨-, -, -, -, aux_sym_5670⟩ := log_le_of_number_field_lem_4 F (auxDef_10936 X)
  rw [← h_step_3403, aux_sym_9513, hsq] at aux_sym_4540
  rw [show -auxDef_10936 X + 1 = Y ^ 2 by rw [h_step_3403]; ring, aux_sym_5670, hsq] at aux_sym_9435
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' aux_sym_4540 aux_sym_9435

end aux_sym_4781.AuxNs3872
