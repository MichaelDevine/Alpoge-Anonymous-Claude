import Proofs.NumberField.NumberFieldPlaceFinrank60
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

theorem aux_lem_33525 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : auxDef_11370 A)
    (hP : numberFieldPlaceFinrankDef_56 C) (h_step_37502 : numberFieldDef_213) (hNe : numberFieldDef_86) (h_step_20790 : numberFieldPlaceLogDef_7) :
    auxDef_376 (auxDef_8167 A C) := by
  intro n q d t hn K _ _ hd L hgen x hx h_step_41736 h_step_34892
  obtain ⟨h_step_14704, hD0, _, hLr⟩ := h_step_20790 K n q L ∅
  have h_step_17593 : 1 ≤ aux_sym_8602 L := by simp only [aux_sym_8602]; linarith
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have aux_sym_9176 : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have aux_sym_10452 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ auxDef_8167 A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ auxDef_8167 A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at aux_sym_10452
  have aux_sym_4153 : (1 : ℝ) ≤ auxDef_8167 A C n q d t := by nlinarith
  have hpos : 0 ≤ (auxDef_8167 A C n q d t : ℝ) * aux_sym_8602 L := by positivity
  have hx0 : 0 ≤ aux_decl_372 x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have aux_sym_6778 := h_step_37502 K n q L x
  by_cases hq : q ≤ n
  · have aux_sym_5980 : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * aux_decl_372 x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h_step_20551 : aux_sym_2782 L ≤ (auxDef_8167 A C n q d t : ℝ) * aux_sym_8602 L := by
    have : aux_sym_2782 L ≤ aux_sym_8602 L := by simp only [aux_sym_8602]; linarith
    nlinarith
  have h_step_18414 : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    h_step_41736 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans h_step_20551)
  obtain ⟨T, h_step_14247, aux_sym_5389, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx h_step_18414
  have h_step_17840 : (A n q d (2 * t + 1) : ℝ) * aux_sym_8602 L ≤ (auxDef_8167 A C n q d t : ℝ) * aux_sym_8602 L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have h_step_27032 : ∀ y : Fin n → K, y ≠ 0 → aux_decl_372 y ≤ (A n q d (2 * t + 1) : ℝ) * aux_sym_8602 L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => h_step_41736 y hy (h.trans h_step_17840)
  have h_step_29876 : (A n q d (2 * t + 1) : ℝ) * aux_sym_8602 L < aux_decl_372 x := lt_of_le_of_lt h_step_17840 h_step_34892
  have key := hS n q d (2 * t + 1) hn K hd L x hx h_step_27032 h_step_29876 T h_step_14247 aux_sym_5389 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have h_step_24630 : (C n q : ℝ) * aux_sym_8602 L * (2 * ((t : ℝ) + 1)) ≤ aux_decl_372 x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * aux_sym_8602 L ≤ (auxDef_8167 A C n q d t : ℝ) * aux_sym_8602 L :=
      mul_le_mul_of_nonneg_right aux_sym_10452 (by linarith)
    nlinarith
  have h_step_48651 : (C n q : ℝ) * aux_sym_8602 L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * aux_decl_372 x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h_step_24630
  nlinarith

end aux_sym_4781.AuxNs4098
