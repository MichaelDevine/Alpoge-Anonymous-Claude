import Proofs.MvPolynomial.MvpolyAlgHomPrime6

namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514 aux_sym_319
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_eq_lem_451 (k s : ℕ) (hk : 1 ≤ k) :
    auxDef_348 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : auxDef_13324 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold auxDef_13324; field_simp
  unfold auxDef_348 auxDef_10795 auxDef_12514
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold auxDef_13324
  push_cast
  field_simp
  ring

theorem aux_le_lem_5658 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem aux_eq_lem_9652 (k s : ℕ) (hk : 1 ≤ k) :
    auxDef_4674 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold auxDef_4674
  rw [aux_eq_lem_451 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem aux_lt_lem_232 (k s : ℕ) (hk : 1 ≤ k) : 0 < auxDef_348 k s := by
  have hX2 := aux_le_lem_5658 k s hk
  have h_step_24650 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [aux_eq_lem_451 k s hk]
  exact one_div_pos.mpr h_step_24650

section powers
variable {a k s : ℕ}

theorem aux_le_lem_4403 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem aux_le_lem_6802 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := aux_le_lem_4403 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem aux_le_lem_4229 (hk : 1 ≤ k) (hs : s ≤ a) : auxDef_3219 k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * auxDef_13324 k) = 4 * (k : ℝ) ^ 4 := by
    unfold auxDef_13324; field_simp; ring
  have hc : auxDef_10795 k s 1 * auxDef_13324 k = 20 * (k : ℝ) ^ 2 * auxDef_348 k s := by
    unfold auxDef_348; field_simp
  have q := aux_le_lem_4403 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (aux_le_lem_6802 hk hs)
  unfold auxDef_3219
  rw [he, hc, aux_eq_lem_451 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end aux_sym_4781.AuxNs6241
