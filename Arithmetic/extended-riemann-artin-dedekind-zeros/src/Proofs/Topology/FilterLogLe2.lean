module

public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1883

theorem aux_sym_3816 {Θ T : ℝ} {c M : ℕ} (hΘ : 2 ≤ Θ) (hc : 1000 * (2 * M + 3) ≤ c) (hT : Θ ^ c ≤ T) :
    2 * (M : ℝ) * Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_50112 : 2 * (M : ℝ) ≤ Θ ^ (2 * M) := by
    have h : 2 * M ≤ 2 ^ (2 * M) := (Nat.lt_two_pow_self).le
    calc 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ (2 * M) : ℕ) : ℝ) := by exact_mod_cast h
      _ = (2 : ℝ) ^ (2 * M) := by push_cast; ring
      _ ≤ Θ ^ (2 * M) := pow_le_pow_left₀ (by norm_num) hΘ _
  have hN : Θ ^ (2 * M + 3) ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 * (2 * M + 3)) ≤ T := (pow_le_pow_right₀ h_step_36657 hc).trans hT
    have h0 : (0 : ℝ) ≤ Θ ^ (1000 * (2 * M + 3)) := by positivity
    calc Θ ^ (2 * M + 3) = (Θ ^ (1000 * (2 * M + 3))) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1; push_cast; ring
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow h0 h1 (by norm_num)
  calc 2 * (M : ℝ) * Θ ^ 3 ≤ Θ ^ (2 * M) * Θ ^ 3 := mul_le_mul_of_nonneg_right h_step_50112 (by positivity)
    _ = Θ ^ (2 * M + 3) := by rw [pow_add]
    _ ≤ _ := hN

def aux_decl_193 (X : ℝ) : ℕ := Nat.log 2 ⌈X⌉₊ + 1

theorem aux_le_lem_7531 (X : ℝ) : X ≤ 2 ^ aux_decl_193 X := by
  calc X ≤ ⌈X⌉₊ := Nat.le_ceil X
    _ ≤ ((2 ^ aux_decl_193 X : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) _).le
    _ = _ := by push_cast; rfl

theorem aux_le_lem_5125 {X : ℝ} (hX : 1 ≤ X) : (2 : ℝ) ^ aux_decl_193 X ≤ 4 * X := by
  have hc : ⌈X⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
  have h1 : 2 ^ Nat.log 2 ⌈X⌉₊ ≤ ⌈X⌉₊ := Nat.pow_log_le_self 2 hc
  have h2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_step_48525 : ((2 ^ Nat.log 2 ⌈X⌉₊ : ℕ) : ℝ) ≤ ⌈X⌉₊ := by exact_mod_cast h1
  calc (2 : ℝ) ^ aux_decl_193 X = 2 * ((2 ^ Nat.log 2 ⌈X⌉₊ : ℕ) : ℝ) := by
        rw [aux_decl_193, pow_succ]; push_cast; ring
    _ ≤ 2 * (⌈X⌉₊ : ℝ) := by linarith
    _ ≤ 4 * X := by linarith

theorem aux_le_lem_8881 (X : ℝ) : 1 ≤ aux_decl_193 X := Nat.le_add_left 1 _

end aux_sym_10207.Filter.AuxNs1883
