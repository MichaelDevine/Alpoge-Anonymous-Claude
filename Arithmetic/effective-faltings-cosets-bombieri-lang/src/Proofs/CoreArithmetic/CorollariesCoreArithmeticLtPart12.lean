module
public import Proofs.CoreArithmetic.CorollariesProd106
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

private lemma core_arithmetic_lt_of_log_lem_2 {a b : ℕ} (ha : 0 < a) (hab : a < b) {k s : ℕ} (hk : 1 ≤ k)
    (hs : s ^ 4 < k ^ 3)
    (hK : ((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ) < k) :
    (1024 : ℝ) * (a : ℝ) ^ k * (k : ℝ) ^ (2 * s + 4) < (b : ℝ) ^ k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  set c := Real.log b - Real.log a with h_step_hyp_13634
  have hc : 0 < c := by
    have : Real.log a < Real.log b := Real.log_lt_log ha' (by exact_mod_cast hab)
    linarith
  set y : ℝ := (k : ℝ) ^ (((8 : ℕ) : ℝ)⁻¹) with h_step_hyp_61354
  have h_step_hyp_40502 : y ^ 8 = k := Real.rpow_inv_natCast_pow core_arithmetic_exists_lem_758.le (by norm_num)
  have hy1 : 1 ≤ y := Real.one_le_rpow hk' (by positivity)
  have hy0 : 0 < y := by linarith
  have h_log_le_hyp_1096 : Real.log k ≤ 8 * y := by
    have h1 : Real.log k = 8 * Real.log y := by
      rw [← h_step_hyp_40502, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos hy0
    linarith
  have h_log_le_hyp_558 : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hsy : (s : ℝ) ≤ y ^ 6 := by
    have h1 : (s : ℝ) ^ 4 < (y ^ 6) ^ 4 := by
      have : (s : ℝ) ^ 4 < (k : ℝ) ^ 3 := by exact_mod_cast hs
      calc (s : ℝ) ^ 4 < (k : ℝ) ^ 3 := this
        _ = (y ^ 6) ^ 4 := by rw [← h_step_hyp_40502]; ring
    exact ((pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1).le
  have hyc : 1071 < c * y := by
    have h1 : 1071 / c < y := by
      have : (1071 / c) ^ 8 < y ^ 8 := by rw [h_step_hyp_40502]; exact hK
      exact (pow_lt_pow_iff_left₀ (by positivity) hy0.le (by norm_num)).1 this
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  have h_le_hyp_7354 : 1 ≤ y ^ 7 := one_le_pow₀ hy1
  have h_le_hyp_7654 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
  have h_log_hyp_8 : Real.log 1024 ≤ 1023 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1024 by norm_num)
    linarith
  have h_eq_hyp_1326 : Real.log 1024 + k * Real.log a + ((2 * s + 4 : ℕ) : ℝ) * Real.log k
      < k * Real.log b := by
    have h1 : ((2 * s + 4 : ℕ) : ℝ) * Real.log k ≤ (2 * y ^ 6 + 4) * (8 * y) := by
      push_cast
      apply mul_le_mul (by linarith) h_log_le_hyp_1096 h_log_le_hyp_558 (by positivity)
    have h2 : (2 * y ^ 6 + 4) * (8 * y) = 16 * y ^ 7 + 32 * y := by ring
    have h3 : (k : ℝ) * Real.log b = k * Real.log a + c * y * y ^ 7 := by
      rw [h_step_hyp_13634, ← h_step_hyp_40502]; ring
    have h4 : 1071 * y ^ 7 < c * y * y ^ 7 := by
      exact mul_lt_mul_of_pos_right hyc (by positivity)
    nlinarith
  have hpos : (0 : ℝ) < 1024 * (a : ℝ) ^ k * (k : ℝ) ^ (2 * s + 4) := by positivity
  rw [← Real.log_lt_log_iff hpos (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  exact h_eq_hyp_1326

def coreArithmeticDef_766 (b : ℕ) : ℕ := (1071 * b) ^ 8 + 1

theorem core_arithmetic_eq_lem_2058 : Primrec coreArithmeticDef_766 := by
  have h1 : Primrec fun b : ℕ => 1071 * b := Primrec.nat_mul.comp (Primrec.const 1071) Primrec.id
  have h2 : Primrec fun b : ℕ => (1071 * b) * (1071 * b) := Primrec.nat_mul.comp h1 h1
  have h4 : Primrec fun b : ℕ => ((1071 * b) * (1071 * b)) * ((1071 * b) * (1071 * b)) :=
    Primrec.nat_mul.comp h2 h2
  have h_dvd_hyp_98 : Primrec fun b : ℕ =>
      (((1071 * b) * (1071 * b)) * ((1071 * b) * (1071 * b))) *
        (((1071 * b) * (1071 * b)) * ((1071 * b) * (1071 * b))) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h4 h4) (Primrec.const 1)
  exact h_dvd_hyp_98.of_eq fun b => by unfold coreArithmeticDef_766; ring

theorem core_arithmetic_lt_lem_80 {a b : ℕ} (hab : a < b) {k : ℕ} (hk : coreArithmeticDef_766 b ≤ k) {H : ℕ}
    (hH : H * H < k ^ 3) : 64 * (k + 1) ^ 4 * a ^ k * H ^ Nat.sqrt H < b ^ k := by
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_pow (by omega), mul_zero, zero_mul]
    exact pow_pos (by omega) k
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have val_fld_2332 : 1 / (b : ℝ) ≤ Real.log b - Real.log a := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    rw [Real.log_div ha'.ne' hb'.ne'] at h1
    have h2 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h3 : 1 / (b : ℝ) ≤ 1 - a / b := by
      rw [div_le_iff₀ hb', sub_mul, div_mul_cancel₀ _ hb'.ne']
      linarith
    linarith
  have h_le_hyp_4358 : ((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ) < k := by
    have hc : 0 < Real.log b - Real.log a := lt_of_lt_of_le (by positivity) val_fld_2332
    have h1 : 1071 / (Real.log b - Real.log a) ≤ 1071 * b := by
      rw [div_le_iff₀ hc]
      have := mul_le_mul_of_nonneg_left val_fld_2332 (show (0 : ℝ) ≤ 1071 * b by positivity)
      rwa [mul_one_div, mul_div_assoc, div_self hb'.ne', mul_one] at this
    have h2 : ((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ) ≤ (1071 * b) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h1 8
    have h3 : ((1071 * b) ^ 8 + 1 : ℝ) ≤ k := by
      have : ((coreArithmeticDef_766 b : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      simpa [coreArithmeticDef_766] using this
    linarith
  set s := Nat.sqrt H with h_step_hyp_21154
  have h_exp_le_hyp_142 : s * s ≤ H := Nat.sqrt_le H
  have h_le_hyp_1842 : s ^ 4 < k ^ 3 := by
    calc s ^ 4 = (s * s) * (s * s) := by ring
      _ ≤ H * H := Nat.mul_le_mul h_exp_le_hyp_142 h_exp_le_hyp_142
      _ < k ^ 3 := hH
  have h_step_hyp_7586 : H ≤ k ^ 2 := by
    by_contra h
    push Not at h
    have h1 : k ^ 2 * k ^ 2 < H * H := Nat.mul_lt_mul'' h h
    have h2 : k ^ 3 ≤ k ^ 2 * k ^ 2 := by
      calc k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right schemes_curves_mem_lem_272 (by norm_num)
        _ = k ^ 2 * k ^ 2 := by ring
    exact absurd hH (not_lt.2 (h2.trans h1.le))
  have h1 : 64 * (k + 1) ^ 4 ≤ 1024 * k ^ 4 := by
    have : (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc 64 * (k + 1) ^ 4 ≤ 64 * (2 * k) ^ 4 := Nat.mul_le_mul_left _ this
      _ = 1024 * k ^ 4 := by ring
  have h2 : H ^ s ≤ k ^ (2 * s) := by
    calc H ^ s ≤ (k ^ 2) ^ s := Nat.pow_le_pow_left h_step_hyp_7586 s
      _ = k ^ (2 * s) := by rw [← pow_mul]
  have h3 : 1024 * a ^ k * k ^ (2 * s + 4) < b ^ k := by
    have := core_arithmetic_lt_of_log_lem_2 ha hab schemes_curves_mem_lem_272 h_le_hyp_1842 h_le_hyp_4358
    exact_mod_cast this
  calc 64 * (k + 1) ^ 4 * a ^ k * H ^ s ≤ 1024 * k ^ 4 * a ^ k * k ^ (2 * s) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
    _ = 1024 * a ^ k * k ^ (2 * s + 4) := by ring
    _ < b ^ k := h3

end Corollaries
