import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace aux_sym_8266.aux_sym_6392.AuxNs1058

open aux_sym_8266.aux_sym_6392

theorem aux_eq_lem_2137 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.aux_sym_7793 ℓ * aux_sym_5232 ℓ / A.aux_sym_6285 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.aux_sym_7793, A.aux_sym_6285, aux_sym_5232, aux_sym_4818]
  push_cast
  field_simp
  ring

theorem aux_eq_lem_16170 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.aux_sym_7793 ℓ * aux_sym_5232 ℓ / A.aux_sym_6285 ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.aux_sym_7793, A.aux_sym_6285, aux_sym_5232, aux_sym_4818]
  push_cast
  field_simp
  ring

theorem aux_eq_lem_8664 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.aux_sym_7793 ℓ * aux_sym_5232 ℓ / A.aux_sym_6285 ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.aux_sym_7793, A.aux_sym_6285, aux_sym_5232, aux_sym_4818]
  push_cast
  field_simp
  ring

theorem aux_eq_lem_536 (ℓ : ℕ) : A.aux_sym_7793 ℓ * aux_sym_5232 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.aux_sym_7793, aux_sym_5232, aux_sym_4818]
  push_cast
  ring

end aux_sym_8266.aux_sym_6392.AuxNs1058

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs1058

theorem aux_lem_33128 : aux_sym_8266.aux_sym_6392.A.auxDef_5815 := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [aux_eq_lem_16170 ℓ h1]
    push_cast
    linarith
  · rw [aux_eq_lem_8664 ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem aux_lem_28809 : aux_sym_8266.aux_sym_6392.A.auxDef_8067 := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h_step_14704 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [aux_eq_lem_8664 ℓ h1] at hn1
  set q : ℝ := A.aux_sym_7793 ℓ * aux_sym_5232 ℓ with hq
  have h_step_12378 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := aux_eq_lem_536 ℓ
  have aux_sym_1386 : 6 ≤ q := by
    rw [h_step_12378]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.aux_sym_1090 ℓ / A.aux_decl_401 ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.aux_sym_1090, A.aux_decl_401, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (aux_sym_5232 ℓ * aux_sym_4818 ℓ ^ 4) = Real.exp ((aux_sym_5232 ℓ * aux_sym_4818 ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have h_step_25706 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have h_step_11388 := Real.log_two_gt_d9
  have hT : ((aux_sym_5232 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [aux_sym_5232, aux_sym_4818]
    push_cast
    ring
  have hD : ((aux_sym_4818 ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [aux_sym_4818]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have aux_sym_1930 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have h_step_37854 : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with h_step_47527
  have h_step_14380 : 0 < L ^ 28 := by positivity
  have h_step_2796 : 0 < L ^ 53 := by positivity
  have aux_sym_7299 : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have h_step_14462 : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left h_step_14462 (by positivity)
    rw [← h_step_12378]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 h_step_37854
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have aux_sym_7858 : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, aux_sym_7858]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_7299 h_step_2796.le) h_step_11388.le (by norm_num) (by positivity)
  nlinarith

end aux_sym_8266.aux_sym_6392
