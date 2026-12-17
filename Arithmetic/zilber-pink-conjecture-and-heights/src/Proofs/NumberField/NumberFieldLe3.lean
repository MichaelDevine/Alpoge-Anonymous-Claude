import Proofs.NumberField.NumberFieldPlaceMvpoly13

namespace aux_sym_5167.AuxNs395.AuxNs1571
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681

private theorem aux_lem_17613 (aux_sym_9614 : numberFieldDef_42) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : auxDef_26 B F ≤ auxDef_26 B' F := by
  obtain ⟨-, hL⟩ := aux_sym_9614 F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem aux_sym_10032 (aux_sym_9614 : numberFieldDef_42) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ auxDef_26 B F := by
  obtain ⟨-, hL⟩ := aux_sym_9614 F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem le_of_number_field_lem_53 (aux_sym_9614 : numberFieldDef_42) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * auxDef_26 B F ≤ auxDef_26 (c * B) F := by
  obtain ⟨-, hL⟩ := aux_sym_9614 F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, h_step_30259, -⟩ := hL (c * B)
  rw [hB, h_step_30259, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem le_of_number_field_lem_83 (aux_sym_9614 : numberFieldDef_42) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * auxDef_26 a F + (m + 2) * R ≤ auxDef_26 b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * auxDef_26 a F ≤ auxDef_26 s F :=
    (le_of_number_field_lem_53 aux_sym_9614 F a m).trans (aux_lem_17613 aux_sym_9614 F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ auxDef_26 s F := by
    have := aux_sym_10032 aux_sym_9614 F ((m + 2) * R)
    push_cast at this
    exact this.trans (aux_lem_17613 aux_sym_9614 F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * auxDef_26 s F ≤ auxDef_26 b F :=
    (le_of_number_field_lem_53 aux_sym_9614 F s 2).trans (aux_lem_17613 aux_sym_9614 F h)
  push_cast at h3
  linarith

theorem le_of_number_field_lem_47 (aux_sym_9614 : numberFieldDef_42) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ auxDef_26 B F :=
  (Nat.cast_nonneg B).trans (aux_sym_10032 aux_sym_9614 F B)

end aux_sym_5167.AuxNs395.AuxNs1571
