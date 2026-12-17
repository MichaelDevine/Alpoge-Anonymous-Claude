module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs2143

theorem log_eq_lem_43 {x : ℤ} (h : 1 ≤ x) : aux_sym_5167.aux_sym_17 x = Real.log x := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h
  unfold aux_sym_5167.aux_sym_17
  rw [abs_of_pos (by linarith), max_eq_right hx]

theorem aux_eq_lem_8884 (x : ℤ) : aux_sym_5167.aux_sym_17 (-x) = aux_sym_5167.aux_sym_17 x := by
  unfold aux_sym_5167.aux_sym_17
  push_cast
  rw [abs_neg]

theorem aux_eq_lem_8314 (x : ℤ) : aux_sym_5167.aux_sym_17 |x| = aux_sym_5167.aux_sym_17 x := by
  unfold aux_sym_5167.aux_sym_17
  push_cast
  rw [abs_abs]

theorem aux_eq_lem_15958 {d : ℤ} (hd : d ≠ 0) (E : ℕ) : aux_sym_5167.aux_sym_17 (d ^ E) = E * aux_sym_5167.aux_sym_17 d := by
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| ^ E := one_le_pow₀ h1
  unfold aux_sym_5167.aux_sym_17
  push_cast
  rw [abs_pow, max_eq_right h1, max_eq_right h2, Real.log_pow]

theorem aux_le_lem_9783 {m : ℤ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    ∃ n : ℤ, 1 ≤ n ∧ X ≤ aux_sym_5167.aux_sym_17 (1 + n * m) ∧ aux_sym_5167.aux_sym_17 (1 + n * m) ≤ X + aux_sym_5167.aux_sym_17 m + 2 ∧
      aux_sym_5167.aux_sym_17 n ≤ X + 1 := by
  set y := Real.exp X with hy
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp X; linarith
  have hN1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hN2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have aux_sym_5187 : 3 ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
  have h_step_53201 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_42370 : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy1 hN1
  have hNN : 1 ≤ ⌈y⌉₊ := by exact_mod_cast h_step_42370
  have h_step_25364 : (1 : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast hNN
  have aux_sym_6589 : (1 : ℤ) ≤ 1 + (⌈y⌉₊ : ℤ) * m := by nlinarith
  refine ⟨⌈y⌉₊, h_step_25364, ?_, ?_, ?_⟩
  · rw [log_eq_lem_43 aux_sym_6589]
    push_cast
    calc X = Real.log y := (Real.log_exp X).symm
      _ ≤ Real.log (1 + (⌈y⌉₊ : ℝ) * m) := Real.log_le_log (by linarith) (by nlinarith)
  · rw [log_eq_lem_43 aux_sym_6589, log_eq_lem_43 hm]
    push_cast
    have ha : 1 + (⌈y⌉₊ : ℝ) * m ≤ (y + 2) * m := by nlinarith
    have hb : (y + 2) * m ≤ y * m * Real.exp 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : (0 : ℝ) ≤ m),
        mul_nonneg (sub_nonneg.2 aux_sym_5187) (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ m))]
    have hc : 1 + (⌈y⌉₊ : ℝ) * m ≤ Real.exp (X + Real.log m + 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      linarith
    calc Real.log (1 + (⌈y⌉₊ : ℝ) * m) ≤ Real.log (Real.exp (X + Real.log m + 2)) :=
          Real.log_le_log (by nlinarith) hc
      _ = X + Real.log m + 2 := Real.log_exp _
  · rw [log_eq_lem_43 h_step_25364]
    push_cast
    have hc : (⌈y⌉₊ : ℝ) ≤ Real.exp (X + 1) := by
      rw [Real.exp_add]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ y)]
    calc Real.log (⌈y⌉₊ : ℝ) ≤ Real.log (Real.exp (X + 1)) := Real.log_le_log (by linarith) hc
      _ = X + 1 := Real.log_exp _

end aux_sym_5167.aux_sym_10678.AuxNs2143

theorem aux_sym_5167.aux_sym_10678.AuxNs2143.aux_lem_29969 : aux_sym_5167.aux_sym_10678.AuxNs2143.auxDef_8443 := by
  unfold aux_sym_5167.aux_sym_10678.AuxNs2143.auxDef_8443
  intro d E X hd hX
  have hM : d ^ E ≠ 0 := pow_ne_zero E hd
  have hm : (1 : ℤ) ≤ |d ^ E| := Int.one_le_abs hM
  obtain ⟨n, hn, h1, h2, h3⟩ := aux_sym_5167.aux_sym_10678.AuxNs2143.aux_le_lem_9783 hm hX
  rw [aux_sym_5167.aux_sym_10678.AuxNs2143.aux_eq_lem_8314, aux_sym_5167.aux_sym_10678.AuxNs2143.aux_eq_lem_15958 hd] at h2
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    refine ⟨-n, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h1
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h2
    · rw [aux_sym_5167.aux_sym_10678.AuxNs2143.aux_eq_lem_8884]; exact h3
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨n, by nlinarith, h1, h2, h3⟩
