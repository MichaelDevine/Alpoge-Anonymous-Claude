module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth
open MvPolynomial

private theorem polynomial_rings_le_lem_1614 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : IsPolynomialRingsLePred90 (polynomialRingsDef_792 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold IsPolynomialRingsLePred90
  have val_fld_5822 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have val_fld_2864 : (t : ℝ) + 1 ≠ 0 := by linarith
  have prop_fld_1244 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_step_hyp_5388 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at prop_fld_1244 h_step_hyp_5388 ⊢
  have h_le_hyp_5262 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have polynomial_rings_eq_lem_1442 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_step_hyp_62116 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h_le_hyp_6742 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h_le_hyp_6742, le_div_iff₀ (by positivity)]
    nlinarith
  have matrix_linear_eq_lem_5150 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have matrix_linear_eq_lem_6442 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_abs_hyp_162 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have matrix_linear_eq_lem_7668 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ polynomial_rings_eq_lem_1442 matrix_linear_eq_lem_5150 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_abs_hyp_162]; linarith)
      _ ≤ 1 / 2 := matrix_linear_eq_lem_6442
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : polynomialRingsDef_792 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold polynomialRingsDef_792
    ring
  have hpn : (1 - x) ^ polynomialRingsDef_792 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ polynomialRingsDef_792 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one polynomial_rings_eq_lem_1442 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg polynomial_rings_eq_lem_1442 _) matrix_linear_eq_lem_7668 _
  have core_arithmetic_eq_lem_3242 : (d : ℝ) * (1 - x) ^ polynomialRingsDef_792 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ polynomialRingsDef_792 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t * (1 - x) ^ polynomialRingsDef_792 d t)
      = ((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t * ((d : ℝ) * (1 - x) ^ polynomialRingsDef_792 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t * 1 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 (by positivity)
    _ = ((2 + δ) ^ 2) ^ polynomialRingsDef_792 d t := mul_one _

private theorem polynomial_rings_eq_lem_840 (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold polynomialRingsDef_224
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem polynomial_rings_eq_lem_228 : IsPolynomialRingsEqPred888 := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold IsLogCoprimeMvpolyNeZeroPred
    intro x y hxy coeff_ne_zero_of_val_lem hC
    have h := hT (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) (by unfold polynomialRingsDef_792; omega) hd _
      (Or.inl (polynomial_rings_le_lem_1614 (by omega) t)) F hF x y hxy coeff_ne_zero_of_val_lem hC
    rw [← polynomial_rings_eq_lem_840 d t]
    exact h
  · unfold IsLogPrimeCoprimeNeZeroPred
    intro S hSp x y hxy coeff_ne_zero_of_val_lem hC
    have h := hS (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) (by unfold polynomialRingsDef_792; omega) hd _
      (Or.inl (polynomial_rings_le_lem_1614 (by omega) t)) F hF S hSp x y hxy coeff_ne_zero_of_val_lem hC
    rw [← polynomial_rings_eq_lem_840 d t]
    exact h

end Arithmetic2.Roth
