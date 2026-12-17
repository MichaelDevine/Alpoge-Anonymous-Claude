module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21.ExpLogNs32

theorem exp_log_le_lem_53 {x A₁ η : ℝ} (hx : 3 ≤ x) (hA₁ : 0 ≤ A₁) (h_step_25833 : 0 < η) (h_step_21851 : η ≤ 1) :
    Real.exp (-((⌊Real.log (x ^ (-A₁)) / η⌋ : ℤ) * η)) ≤ x ^ (A₁ + 2) := by
  have hx0 : 0 < x := by linarith
  have aux_sym_5417 : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hx0 _
  set a := Real.log (x ^ (-A₁)) / η with ha
  have hfl : a - 1 < ((⌊a⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor a
  have h2 : (a - 1) * η < ((⌊a⌋ : ℤ) : ℝ) * η := mul_lt_mul_of_pos_right hfl h_step_25833
  have h3 : a * η = -A₁ * Real.log x := by rw [ha, div_mul_cancel₀ _ h_step_25833.ne', aux_sym_5417]
  have aux_sym_7560 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have h_step_24669 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem aux_le_lem_6393 {x A ℓ n : ℝ} {k : ℕ} (hk : (2 : ℝ) ^ k ≤ x ^ (2 * A + 2)) (aux_sym_9466 : 4 ≤ A)
    (hL : 1 ≤ Real.log x) (hℓ : 1 ≤ ℓ) (hn : 100 * (6 * A + 8) * Real.log x ^ 2 * ℓ ^ 2 ≤ n) :
    100 * (((k + 1 : ℕ) : ℝ) + 1) * ℓ ≤ n := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hL
    linarith
  have hax : 0 < |x| := abs_pos.mpr hx0
  have h1 : (2 : ℝ) ^ k ≤ |x| ^ (2 * A + 2) :=
    hk.trans ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _))
  have h2 : (k : ℝ) * Real.log 2 ≤ (2 * A + 2) * Real.log x := by
    have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_rpow hax, Real.log_abs] at h
  have aux_sym_7560 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_9068 : (k : ℝ) ≤ 3 * (A + 1) * Real.log x := by
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_7560.le aux_sym_6142,
      mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) (by linarith : (0 : ℝ) ≤ Real.log x)]
  have aux_sym_969 : (k : ℝ) + 2 ≤ (3 * A + 5) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * ℓ := by nlinarith
  have hs1 : ((k : ℝ) + 2) * ℓ ≤ (3 * A + 5) * (Real.log x * ℓ) := by
    have h := mul_le_mul_of_nonneg_right aux_sym_969 (by linarith : (0 : ℝ) ≤ ℓ)
    linarith
  have h_step_26524 : (6 * A + 8) * 1 ≤ (6 * A + 8) * (Real.log x * ℓ) :=
    mul_le_mul_of_nonneg_left hu (by linarith)
  have aux_sym_4074 : (3 * A + 5) * (Real.log x * ℓ) ≤ (6 * A + 8) * (Real.log x * ℓ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (6 * A + 8) * (Real.log x * ℓ) - (3 * A + 5))
      (by linarith : (0 : ℝ) ≤ Real.log x * ℓ)]
  push_cast
  nlinarith

theorem aux_sym_10458 {x A T y n : ℝ} (hT : 100 ≤ T) (h_step_4636 : T ≤ y) (hL : 2 ≤ Real.log x) (aux_sym_9466 : 4 ≤ A)
    (hn : 100 * (6 * A + 8) * Real.log x ^ 2 * Real.log y ^ 2 ≤ n) :
    (100 * Real.log T) ^ 2 ≤ n := by
  have aux_sym_4786 : 0 < T := by linarith
  have h1 : Real.log T ≤ Real.log y := Real.log_le_log aux_sym_4786 h_step_4636
  have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hsq : Real.log T * Real.log T ≤ Real.log y * Real.log y :=
    mul_le_mul h1 h1 h0 (le_trans h0 h1)
  have hL2 : 4 ≤ Real.log x ^ 2 := by nlinarith
  have hc : (10000 : ℝ) ≤ 100 * (6 * A + 8) * Real.log x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * A + 8 - 32)
      (by linarith : (0 : ℝ) ≤ Real.log x ^ 2 - 4)]
  have hy2 : 0 ≤ Real.log y ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc hy2]

end aux_sym_10207.AuxNs200.AuxStruct21.ExpLogNs32
