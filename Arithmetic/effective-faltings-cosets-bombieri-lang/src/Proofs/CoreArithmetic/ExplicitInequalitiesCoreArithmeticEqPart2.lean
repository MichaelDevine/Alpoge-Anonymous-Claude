module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2234

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

namespace CoreArithmeticNs434

private lemma core_arithmetic_eq_lem_15976 (k : ℕ) : IsArtinGaloisExistsPred114 k 1 :=
  ⟨Nat.one_pos, fun _ hl hdvd => absurd hdvd hl.not_dvd_one⟩

private lemma core_arithmetic_eq_lem_7336 :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (3 : ℕ) + 1 / (2 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma core_arithmetic_eq_lem_11524 :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (2 : ℕ) + 1 / (3 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma core_arithmetic_le_lem_4650 {K n : ℕ} (h : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K) : n ≤ (K + 1) ^ 14 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h1 : (n : ℝ) ≤ ((K : ℝ) + 1) ^ (14 : ℕ) := by
    calc (n : ℝ) = ((n : ℝ) ^ (217 / 3000 : ℝ)) ^ ((217 / 3000 : ℝ)⁻¹) :=
          (Real.rpow_rpow_inv h0 (by norm_num)).symm
      _ ≤ ((K : ℝ) + 1) ^ ((217 / 3000 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ ((K : ℝ) + 1) ^ (14 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
      _ = ((K : ℝ) + 1) ^ (14 : ℕ) := by norm_cast
  exact_mod_cast h1

private lemma core_arithmetic_le_lem_5564 {K : ℝ} (hK : IsAbsNeZeroPred2 (1 / 10) K) {n : ℕ}
    (hn : IsPrimeEqZeroPred22 n) (hm : IsArtinGaloisExistsPred114 3 (n + 1)) : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (n : ℤ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have h_lt_hyp_2276 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((n + 1 : ℕ) : ℤ) (n : ℤ) 1 3 2 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h_lt_hyp_2276) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hm) (by rw [Int.natAbs_natCast]; exact hn)
    (by simpa using core_arithmetic_eq_lem_15976 100) (by push_cast; ring)
  have hM : (n : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((n + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((n : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_trans (le_max_left _ _) (le_max_right _ _))
    push_cast
    rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [core_arithmetic_eq_lem_7336, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

private lemma core_arithmetic_le_lem_1946 {K : ℝ} (hK : IsAbsNeZeroPred2 (1 / 10) K) {m : ℕ}
    (hn : IsPrimeEqZeroPred22 (m + 1)) (hm : IsArtinGaloisExistsPred114 3 m) : ((m + 1 : ℕ) : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (m : ℤ) ≠ 0 := by exact_mod_cast hm.1.ne'
  have h_lt_hyp_2276 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((m + 1 : ℕ) : ℤ) (m : ℤ) 1 2 3 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h_lt_hyp_2276) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hn) (by rw [Int.natAbs_natCast]; exact hm)
    (by simpa using core_arithmetic_eq_lem_15976 100) (by push_cast; ring)
  have hM : ((m + 1 : ℕ) : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((m + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((m : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [core_arithmetic_eq_lem_11524, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

end CoreArithmeticNs434

open CoreArithmeticNs434 in
theorem abs_eq_lem_606 : CoreArithmeticNs434 := by
  intro K hK n m hn hm hnm
  rcases hnm with rfl | rfl
  · exact core_arithmetic_le_lem_4650 (core_arithmetic_le_lem_5564 hK hn hm)
  · exact core_arithmetic_le_lem_4650 (core_arithmetic_le_lem_1946 hK hn hm)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
