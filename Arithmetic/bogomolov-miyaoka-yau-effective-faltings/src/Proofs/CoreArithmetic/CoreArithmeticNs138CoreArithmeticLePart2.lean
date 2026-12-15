module
public import Proofs.CoreArithmetic.CoreArithmeticNs138DefsCoeffEqZero
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

namespace CoreArithmeticNs2168

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem core_arithmetic_le_lem_6048 (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem core_arithmetic_le_lem_3836 (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (h_finrank_le_hyp_74 : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h_finrank_le_hyp_74
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem abs_le_lem_1132 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem core_arithmetic_le_lem_6822 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (abs_le_lem_1132 w h k.succ_pos) ih

end CoreArithmeticNs2168

open CoreArithmeticNs2168 in
theorem core_arithmetic_le_lem_3674 : CoreArithmeticNs2168 := by
  intro L _ _ w m d h_finrank_le_hyp_74
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (core_arithmetic_le_lem_6048 w d) (core_arithmetic_le_lem_3836 w h h_finrank_le_hyp_74))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (core_arithmetic_le_lem_6822 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (core_arithmetic_le_lem_6822 w h d))]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
