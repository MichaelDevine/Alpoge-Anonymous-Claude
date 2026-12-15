import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2

namespace ExplicitBounds

private theorem log_abs_le_lem_10 {x : ℤ} (hx : x ≠ 0) : Arithmetic2.artinGaloisDef x = Real.log x := by
  have h : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  rw [Arithmetic2.artinGaloisDef, max_eq_right h, Real.log_abs]

theorem core_arithmetic_le_lem_1808 {d : ℤ} (E : ℕ) {X : ℝ} (hd : d ≠ 0) (hX : 0 ≤ X) :
    ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ Arithmetic2.artinGaloisDef (1 + a * d ^ E) ∧
      Arithmetic2.artinGaloisDef (1 + a * d ^ E) ≤ X + E * Arithmetic2.artinGaloisDef d + 2 ∧ Arithmetic2.artinGaloisDef a ≤ X + 1 := by
  have h_finrank_lt_hyp_2 : d ^ E ≠ 0 := pow_ne_zero E hd
  set n := ⌈Real.exp X⌉₊
  obtain ⟨a, ha, habs⟩ : ∃ a : ℤ, a * d ^ E = n * |d ^ E| ∧ |a| = n := by
    rcases abs_choice (d ^ E) with h | h
    · exact ⟨n, by rw [h], Nat.abs_cast n⟩
    · exact ⟨-n, by rw [h]; ring, by rw [abs_neg, Nat.abs_cast]⟩
  have diff_on_diff_exists_lem_8 : E * Arithmetic2.artinGaloisDef d = Real.log ((|d ^ E| : ℤ) : ℝ) := by
    rw [log_abs_le_lem_10 hd, ← Real.log_pow, Int.cast_abs, Real.log_abs, Int.cast_pow]
  set m := |d ^ E|
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Int.one_le_abs h_finrank_lt_hyp_2
  have hy : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hn : Real.exp X ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have core_arithmetic_eq_lem_15176 : (0 : ℝ) < 1 + n * m := by positivity
  have hv' : (1 + n * m : ℤ) ≠ 0 := by exact_mod_cast core_arithmetic_eq_lem_15176.ne'
  refine ⟨a, by rw [ha]; positivity, ?_, ?_, ?_⟩
  · rw [ha, log_abs_le_lem_10 hv', Real.le_log_iff_exp_le (by exact_mod_cast core_arithmetic_eq_lem_15176)]
    push_cast
    nlinarith
  · rw [ha, diff_on_diff_exists_lem_8, log_abs_le_lem_10 hv', Real.log_le_iff_le_exp (by exact_mod_cast core_arithmetic_eq_lem_15176), Real.exp_add,
      Real.exp_add, Real.exp_log (by positivity)]
    push_cast
    have h2 : Real.exp X + 2 ≤ Real.exp X * Real.exp 2 := by
      nlinarith [Real.add_one_le_exp 2]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ m)]
  · have ha0 : a ≠ 0 := by
      rw [← abs_ne_zero, habs]
      exact_mod_cast Nat.one_le_iff_ne_zero.mp (Nat.one_le_cast.mp (hy.trans hn))
    rw [log_abs_le_lem_10 ha0, ← Real.log_abs, ← Int.cast_abs, habs, Real.log_le_iff_le_exp (by positivity),
      Real.exp_add]
    push_cast
    nlinarith [Real.add_one_le_exp 1]

end ExplicitBounds
