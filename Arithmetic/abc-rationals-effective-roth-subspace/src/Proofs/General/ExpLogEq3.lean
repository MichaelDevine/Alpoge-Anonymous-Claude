import Proofs.WittVector.WittNumberFieldMvpoly52

namespace aux_sym_4781

private theorem log_eq_lem_16 {x : ℤ} (hx : x ≠ 0) : aux_sym_5167.aux_sym_17 x = Real.log x := by
  have h : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  rw [aux_sym_5167.aux_sym_17, max_eq_right h, Real.log_abs]

theorem aux_le_lem_2706 {d : ℤ} (E : ℕ) {X : ℝ} (hd : d ≠ 0) (hX : 0 ≤ X) :
    ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ aux_sym_5167.aux_sym_17 (1 + a * d ^ E) ∧
      aux_sym_5167.aux_sym_17 (1 + a * d ^ E) ≤ X + E * aux_sym_5167.aux_sym_17 d + 2 ∧ aux_sym_5167.aux_sym_17 a ≤ X + 1 := by
  have h_step_9963 : d ^ E ≠ 0 := pow_ne_zero E hd
  set n := ⌈Real.exp X⌉₊
  obtain ⟨a, ha, habs⟩ : ∃ a : ℤ, a * d ^ E = n * |d ^ E| ∧ |a| = n := by
    rcases abs_choice (d ^ E) with h | h
    · exact ⟨n, by rw [h], Nat.abs_cast n⟩
    · exact ⟨-n, by rw [h]; ring, by rw [abs_neg, Nat.abs_cast]⟩
  have aux_sym_5417 : E * aux_sym_5167.aux_sym_17 d = Real.log ((|d ^ E| : ℤ) : ℝ) := by
    rw [log_eq_lem_16 hd, ← Real.log_pow, Int.cast_abs, Real.log_abs, Int.cast_pow]
  set m := |d ^ E|
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Int.one_le_abs h_step_9963
  have hy : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hn : Real.exp X ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have aux_sym_6589 : (0 : ℝ) < 1 + n * m := by positivity
  have hv' : (1 + n * m : ℤ) ≠ 0 := by exact_mod_cast aux_sym_6589.ne'
  refine ⟨a, by rw [ha]; positivity, ?_, ?_, ?_⟩
  · rw [ha, log_eq_lem_16 hv', Real.le_log_iff_exp_le (by exact_mod_cast aux_sym_6589)]
    push_cast
    nlinarith
  · rw [ha, aux_sym_5417, log_eq_lem_16 hv', Real.log_le_iff_le_exp (by exact_mod_cast aux_sym_6589), Real.exp_add,
      Real.exp_add, Real.exp_log (by positivity)]
    push_cast
    have h2 : Real.exp X + 2 ≤ Real.exp X * Real.exp 2 := by
      nlinarith [Real.add_one_le_exp 2]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ m)]
  · have ha0 : a ≠ 0 := by
      rw [← abs_ne_zero, habs]
      exact_mod_cast Nat.one_le_iff_ne_zero.mp (Nat.one_le_cast.mp (hy.trans hn))
    rw [log_eq_lem_16 ha0, ← Real.log_abs, ← Int.cast_abs, habs, Real.log_le_iff_le_exp (by positivity),
      Real.exp_add]
    push_cast
    nlinarith [Real.add_one_le_exp 1]

end aux_sym_4781
