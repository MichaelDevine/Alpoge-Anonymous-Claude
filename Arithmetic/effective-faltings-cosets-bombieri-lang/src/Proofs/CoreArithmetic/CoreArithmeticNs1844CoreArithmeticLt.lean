module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844LogExistsPred2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

namespace CoreArithmeticNs2642

theorem core_arithmetic_lt_lem_62 {b : ℤ} {n : ℕ} (hn : b.natAbs < n) :
    0 < (Nat.factorial n : ℤ) + b := by
  have h1 : n ≤ Nat.factorial n := Nat.self_le_factorial n
  omega

theorem abs_le_lem_4 (hR : IsCoreArithmeticLePred68) {K : ℝ}
    (hK : IsAbsNeZeroPred32 1 K) {b : ℤ} (hb : b ≠ 0) {n : ℕ} (hn : b.natAbs < n) :
    (Nat.factorial n : ℝ) ≤ (|K| + 1) * |(b : ℝ)| ^ 3 *
      (4 : ℝ) ^ (2 * (n + abelianHeightsDef_350 ((Nat.factorial n : ℤ) + b).natAbs)) := by
  have coeff_ne_zero_of_val_lem : (Nat.factorial n : ℤ) + b ≠ 0 := (core_arithmetic_lt_lem_62 hn).ne'
  have supp_coeff_le_of_mvpoly_poly_lem_80 := hK b n hb coeff_ne_zero_of_val_lem
  rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at supp_coeff_le_of_mvpoly_poly_lem_80
  have h_integral_hyp_2 : (coreArithmeticDef_1038 ((Nat.factorial n : ℤ) + b) : ℝ) ≤
      (4 : ℝ) ^ abelianHeightsDef_350 ((Nat.factorial n : ℤ) + b).natAbs := by
    unfold coreArithmeticDef_1038
    exact_mod_cast hR _
  have hr0 : (0 : ℝ) ≤ coreArithmeticDef_1038 ((Nat.factorial n : ℤ) + b) := Nat.cast_nonneg _
  calc (Nat.factorial n : ℝ)
      ≤ K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * coreArithmeticDef_1038 ((Nat.factorial n : ℤ) + b)) ^ 2 :=
        supp_coeff_le_of_mvpoly_poly_lem_80
    _ ≤ (|K| + 1) * |(b : ℝ)| *
          ((4 : ℝ) ^ n * |(b : ℝ)| * coreArithmeticDef_1038 ((Nat.factorial n : ℤ) + b)) ^ 2 := by
        gcongr
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| *
          (4 : ℝ) ^ abelianHeightsDef_350 ((Nat.factorial n : ℤ) + b).natAbs) ^ 2 := by
        gcongr
    _ = (|K| + 1) * |(b : ℝ)| ^ 3 *
          (4 : ℝ) ^ (2 * (n + abelianHeightsDef_350 ((Nat.factorial n : ℤ) + b).natAbs)) := by
        ring

end CoreArithmeticNs2642

open CoreArithmeticNs2642 in
theorem core_arithmetic_eq_lem_1552 : CoreArithmeticNs2642 := by
  intro hR hLog ⟨K, hK⟩ b hb
  set A : ℝ := (|K| + 1) * |(b : ℝ)| ^ 3 with hA
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg K])
    (one_le_pow₀ hb1)
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA1
  set T : ℝ := 2 * (1 + 2 * Real.log 4 + Real.log A) with hT
  refine ⟨1 / (4 * Real.log 4), by positivity, max (b.natAbs + 1) ⌈Real.exp T⌉₊, ?_⟩
  intro n hn
  have hn1 : b.natAbs < n := by have := le_max_left (b.natAbs + 1) ⌈Real.exp T⌉₊; omega
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have matrix_linear_eq_lem_5150 : Real.exp T ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have hy : T ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos T) matrix_linear_eq_lem_5150
    rwa [Real.log_exp] at this
  set P := abelianHeightsDef_350 ((Nat.factorial n : ℤ) + b).natAbs with hP
  have h_le_hyp_9768 := abs_le_lem_4 hR hK hb hn1
  rw [← hA, ← hP] at h_le_hyp_9768
  have hpos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have diff_on_diff_exists_lem_8 := Real.log_le_log hpos h_le_hyp_9768
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at diff_on_diff_exists_lem_8
  have artin_galois_eq_lem_5610 := hLog n
  push_cast at diff_on_diff_exists_lem_8
  have h1 : (n : ℝ) * (1 + 2 * Real.log 4 + Real.log A) ≤ (n : ℝ) * Real.log n / 2 := by
    have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ n)
    rw [hT] at this
    linarith
  have h2 : Real.log A ≤ (n : ℝ) * Real.log A := by nlinarith
  have h3 : (n : ℝ) * Real.log n ≤ 4 * Real.log 4 * P := by nlinarith
  rw [show 1 / (4 * Real.log 4) * (n : ℝ) * Real.log n = (n : ℝ) * Real.log n / (4 * Real.log 4)
    by ring, div_le_iff₀ (by positivity)]
  linarith

end Arithmetic2.CoreArithmeticNs1844
