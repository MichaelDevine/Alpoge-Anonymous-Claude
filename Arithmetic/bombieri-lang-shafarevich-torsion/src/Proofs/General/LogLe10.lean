import Proofs.NumberField.NumberFieldMvpolyMatrixLe
import Proofs.General.AuxLemmas126
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank7

set_option autoImplicit false

namespace AuxNs4446
open AuxNs604 aux_sym_5167.AuxNs395

variable (hQ : AuxNs5905 fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1)
include hQ

theorem aux_lem_443 {de : ℕ} (hde : 2 ≤ de) : ∃ c, 0 < c ∧ 2 * c ≤ const de ∧ AuxNs2446 de c := by
  obtain ⟨N, hN⟩ : ∃ N, N = 832 * ((2 * de + 2) * (de + 1)) * (4 * aux_sym_7170 de) + 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, de ^ (Nat.log de N + 1) = e := ⟨_, rfl⟩
  have e₁ : N < e := he ▸ Nat.lt_pow_succ_log_self (by omega) _
  have e₂ : e ≤ de * N := by
    rw [← he, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have e₃ : 3 * e ≤ (16 * de) ^ 5 := (Nat.mul_le_mul_left 3 e₂).trans (by rw [hN]; exact aux_le_lem_2402 hde)
  have e₄ : 4 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have n₁ : de ≤ e := he ▸ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have n₂ : aux_sym_7170 de ≤ e := by
    have := Nat.le_mul_of_pos_left (4 * aux_sym_7170 de) (show 0 < 832 * ((2 * de + 2) * (de + 1)) by positivity)
    omega
  obtain ⟨m, hm⟩ : ∃ m, e ^ 2 + e ^ 2 = m + 3 := ⟨e ^ 2 + e ^ 2 - 3, by omega⟩
  have hT := aux_lem_16222 hQ (m := m) (by omega) rfl
  obtain ⟨b₁, b₂⟩ := aux_le_lem_7051 e₃ hm (by omega)
  beta_reduce at hT
  generalize 10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 = y at hT b₁ b₂
  have c₁ := aux_le_lem_8173 (E := 2 ^ 2 ^ 2 ^ y + 1) n₁ n₂ hm (by omega) (b₁.trans ((Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)).trans (Nat.le_succ _)))
  have c₂ := aux_le_lem_2658 (m := m) (le_trans ((Nat.le_self_pow four_ne_zero _).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) b₁) b₂
  generalize 2 ^ 2 ^ 2 ^ y + 1 = E at hT c₁ c₂
  generalize (2 ^ (E + 2)) ^ (E + 1) ^ m = P at hT c₁
  have hC : (1 : ℝ) ≤ 4 * aux_sym_7170 de := by linarith [aux_le_lem_9278 de]
  have d0 : (0 : ℝ) < de := by exact_mod_cast (by omega : 0 < de)
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have aux_sym_7269 := aux_lem_31151 hde hC (aux_sym_8401 hde) he (by rw [hN] at e₁; exact_mod_cast e₁) (aux_lem_10120 (by omega) hm hT)
  refine ⟨_, Nat.mul_pos two_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _),
    c₁.trans (Nat.pow_le_pow_right two_pos c₂),
    aux_lem_11561 hde hC (aux_sym_8401 hde) (by positivity) (by positivity) (by positivity) aux_sym_7269 ?_⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_div, inv_inv, aux_sym_134]
  push_cast
  exact le_rfl

theorem aux_lem_27843 : numberFieldFinrankDef_13 := fun _ hde =>
  have ⟨_, h₀, h₁, h⟩ := aux_lem_443 hQ hde
  h.mono hde h₀ ((Nat.le_mul_of_pos_left _ two_pos).trans h₁)

theorem aux_lem_19570 : numberFieldFinrankFinsetDef_28 := fun de hde => AuxNs2446.aux_decl_996 hde (aux_lem_27843 hQ de hde)

theorem aux_lem_1441 : weierstrassNumberFieldFinrankDef_60 := fun K _ _ _ W _ T hT =>
  have ⟨_, _, h₁, h⟩ := aux_lem_443 hQ (by norm_num : 2 ≤ 4)
  (h.aux_decl_185 K W T hT).trans (Nat.mul_le_mul_right _ h₁)

theorem aux_lem_32445 : numberFieldFinrankOptionDef := fun de hde K _ _ f x hx => by
  obtain ⟨c, h₀, h₁, h⟩ := aux_lem_443 hQ hde
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  exact le_trans (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (aux_lem_17130 de hde K f ∅).1)
    (pow_pos (zero_lt_one.trans_le D1) _) (pow_le_pow_right₀ D1 (Nat.mul_le_mul_right _ h₁))) (h.finrank_le_of_number_field_option_lem hde h₀ K f x hx)

end AuxNs4446
