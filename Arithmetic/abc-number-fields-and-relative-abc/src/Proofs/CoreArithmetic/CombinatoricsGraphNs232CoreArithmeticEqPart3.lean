import Proofs.CoreArithmetic.ECoreArithmeticLePart4

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.CombinatoricsGraphNs232
open Arithmetic2.E

theorem core_arithmetic_eq_lem_7926 : IsCoreArithmeticLePred168 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩

theorem core_arithmetic_le_lem_5128 : IsCoreArithmeticLePred312 := by
  intro Q x y w w' hQ hx hy
  have h_step_hyp_9322 : (1:ℝ) ≤ Q := hQ.out
  have h_ne_zero_hyp_604 : Q ≠ 0 := (lt_of_lt_of_le one_pos h_step_hyp_9322).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ h_ne_zero_hyp_604]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)

theorem core_arithmetic_le_lem_1414 : IsCoreArithmeticLePred234 := by
  intro Q x y w w' hQ hx hy
  have h_le_hyp_5894 : (2:ℝ) ≤ Q := hQ.out
  have h_step_hyp_9322 : (1:ℝ) ≤ Q := by linarith
  have h_ne_zero_hyp_604 : Q ≠ 0 := (lt_of_lt_of_le one_pos h_step_hyp_9322).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ h_step_hyp_9322 (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ h_step_hyp_9322 (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ h_ne_zero_hyp_604, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left h_le_hyp_5894 h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

theorem core_arithmetic_eq_lem_13700 : IsCoreArithmeticLePred248 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le

theorem core_arithmetic_le_lem_4170 : IsCoreArithmeticLePred420 := by
  intro Q x w hQ hx
  have h_step_hyp_9322 : (1:ℝ) ≤ Q := hQ.out
  have h_ne_zero_hyp_604 : Q ≠ 0 := (lt_of_lt_of_le one_pos h_step_hyp_9322).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have h_lt_hyp_1256 : w ≤ m + m := by omega
  have h_eq_hyp_5318 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ h_step_hyp_9322 h_lt_hyp_1256
      _ = Q ^ m * Q ^ m := zpow_add₀ h_ne_zero_hyp_604 m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self h_eq_hyp_5318

theorem abs_le_lem_2384 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem core_arithmetic_le_lem_6444 : IsCoreArithmeticLePred98 := by
  intro Q k hQ
  have h_le_hyp_5894 : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [abs_le_lem_2384 k]
    _ ≤ Q ^ k := by gcongr

theorem core_arithmetic_ne_zero_lem_596 : CardSumStruct4 := by
  intro ι Q s f w k hQ hcard hf
  have h_ne_zero_hyp_604 : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have h_mem_hyp_2872 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard h_mem_hyp_2872
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ h_ne_zero_hyp_604, zpow_natCast]

end Arithmetic2.E.CombinatoricsGraphNs232
