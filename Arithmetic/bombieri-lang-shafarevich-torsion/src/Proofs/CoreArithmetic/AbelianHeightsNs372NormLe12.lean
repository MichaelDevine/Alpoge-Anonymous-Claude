import Proofs.AbelianHeights.AbelianHeightsNs372CardLe96
import Proofs.CoreArithmetic.AbelianHeightsNs372MatrixLinearEq
import Proofs.AbelianHeights.AbelianHeightsNs372Const

set_option autoImplicit false

namespace AbelianHeightsNs372
open MatrixLinearNs184 Arithmetic2.PointBounds

variable (hQ : MatrixLinearQuotientsNs fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1)
include hQ

theorem norm_le_lem_12 {de : ℕ} (hde : 2 ≤ de) : ∃ c, 0 < c ∧ 2 * c ≤ const de ∧ AbelianHeightsNs204 de c := by
  obtain ⟨N, hN⟩ : ∃ N, N = 832 * ((2 * de + 2) * (de + 1)) * (4 * IsLogPrimeEqPred de) + 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, de ^ (Nat.log de N + 1) = e := ⟨_, rfl⟩
  have e₁ : N < e := he ▸ Nat.lt_pow_succ_log_self (by omega) _
  have e₂ : e ≤ de * N := by
    rw [← he, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have e₃ : 3 * e ≤ (16 * de) ^ 5 := (Nat.mul_le_mul_left 3 e₂).trans (by rw [hN]; exact core_arithmetic_le_lem_1650 hde)
  have e₄ : 4 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have n₁ : de ≤ e := he ▸ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have n₂ : IsLogPrimeEqPred de ≤ e := by
    have := Nat.le_mul_of_pos_left (4 * IsLogPrimeEqPred de) (show 0 < 832 * ((2 * de + 2) * (de + 1)) by positivity)
    omega
  obtain ⟨m, hm⟩ : ∃ m, e ^ 2 + e ^ 2 = m + 3 := ⟨e ^ 2 + e ^ 2 - 3, by omega⟩
  have hT := abelian_heights_prop_lem_368 hQ (m := m) (by omega) rfl
  obtain ⟨b₁, b₂⟩ := witt_subspace_le_lem_906 e₃ hm (by omega)
  beta_reduce at hT
  generalize 10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 = y at hT b₁ b₂
  have c₁ := witt_subspace_le_lem_1034 (E := 2 ^ 2 ^ 2 ^ y + 1) n₁ n₂ hm (by omega) (b₁.trans ((Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)).trans (Nat.le_succ _)))
  have c₂ := witt_subspace_le_of_mono_lem (m := m) (le_trans ((Nat.le_self_pow four_ne_zero _).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) b₁) b₂
  generalize 2 ^ 2 ^ 2 ^ y + 1 = E at hT c₁ c₂
  generalize (2 ^ (E + 2)) ^ (E + 1) ^ m = P at hT c₁
  have hC : (1 : ℝ) ≤ 4 * IsLogPrimeEqPred de := by linarith [log_height_abs_ne_zero_lem de]
  have d0 : (0 : ℝ) < de := by exact_mod_cast (by omega : 0 < de)
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := abs_prop_lem_72 hde hC (abelian_heights_eq_lem_2442 hde) he (by rw [hN] at e₁; exact_mod_cast e₁) (witt_subspace_prop_lem_288 (by omega) hm hT)
  refine ⟨_, Nat.mul_pos two_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _),
    c₁.trans (Nat.pow_le_pow_right two_pos c₂),
    abelian_heights_prop_lem_260 hde hC (abelian_heights_eq_lem_2442 hde) (by positivity) (by positivity) (by positivity) matrix_linear_mem_of_mvpoly_poly_lem_134 ?_⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_div, inv_inv, matrix_linear_eq_lem_60]
  push_cast
  exact le_rfl

theorem core_arithmetic_eq_lem_21542 : IsMvpolyPolyFinrankExistsPred18 := fun _ hde =>
  have ⟨_, h₀, h₁, h⟩ := norm_le_lem_12 hQ hde
  h.mono hde h₀ ((Nat.le_mul_of_pos_left _ two_pos).trans h₁)

theorem core_arithmetic_eq_lem_15160 : IsFinrankCardLePred2 := fun de hde => AbelianHeightsNs204.IsAbsExistsPred370 hde (core_arithmetic_eq_lem_21542 hQ de hde)

theorem core_arithmetic_eq_lem_980 : FinrankCardStruct10 := fun K _ _ _ W _ T hT =>
  have ⟨_, _, h₁, h⟩ := norm_le_lem_12 hQ (by norm_num : 2 ≤ 4)
  (h.core_arithmetic_eq_lem_118 K W T hT).trans (Nat.mul_le_mul_right _ h₁)

theorem core_arithmetic_eq_lem_25042 : IsFinrankLePred82 := fun de hde K _ _ f x hx => by
  obtain ⟨c, h₀, h₁, h⟩ := norm_le_lem_12 hQ hde
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  exact le_trans (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (abelian_heights_le_lem_594 de hde K f ∅).1)
    (pow_pos (zero_lt_one.trans_le D1) _) (pow_le_pow_right₀ D1 (Nat.mul_le_mul_right _ h₁))) (h.finrank_le_lem_164 hde h₀ K f x hx)

end AbelianHeightsNs372
