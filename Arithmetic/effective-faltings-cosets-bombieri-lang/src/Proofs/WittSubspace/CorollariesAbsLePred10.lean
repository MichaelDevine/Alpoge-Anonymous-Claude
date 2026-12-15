module
public import Proofs.LinearRecurrence.CorollariesProdMem386
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart36
public import Proofs.WittSubspace.CorollariesPadicLe2
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Corollaries

open AbcStatement

def IsAbsLePred10 (k : ℕ) : ℕ := max 100 (257 * k + 1)

private theorem abs_le_lem_372 : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := abs_le_lem_372 (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1] at ih
    rw [e2]
    linarith

private theorem abs_le_lem_40 (b : ℕ) : 2 * Nat.log 2 b ≤ b + 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Nat.pow_log_le_self 2 hb
    have h2 := abs_le_lem_372 (Nat.log 2 b)
    linarith

theorem mono_eq_lem_94 : Monotone IsAbsLePred10 := by
  intro a b hab
  exact max_le_max le_rfl (by omega)

theorem log_prime_le_lem_2 : Primrec IsAbsLePred10 := by
  unfold IsAbsLePred10
  exact Primrec.nat_max.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 257) Primrec.id) (Primrec.const 1))

theorem witt_subspace_not_of_log_prime_lem {K : ℕ → ℕ → ℕ → ℕ} (hK : IsSeparableCoeffNatDegNeZeroPred2 K) (n m b : ℕ)
    (hn : IsAbsLePred10 (K 100 (Nat.factorial 100) 1) ≤ n) (hm : 100 ≤ m) (hmn : 2 * m < n)
    (diff_on_diff_exists_lem_8 : (m : ℝ) ≤ 10 * Real.logb 2 n) (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b)
    (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 100 (Nat.factorial 100) 1
  have h_le_hyp_8436 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have matrix_linear_eq_lem_14132 : 257 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h_le_hyp_9960 : (257 : ℝ) * k + 1 ≤ n := by exact_mod_cast matrix_linear_eq_lem_14132
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmn' : m ≤ n := by omega
  have hD : n.descFactorial m ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have h_le_hyp_11280 : n.descFactorial 100 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hm)
  have h_integral_hyp_2 : naturalRadical (n.descFactorial 100) ≤ naturalRadical (n.descFactorial m) := by
    unfold naturalRadical
    apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h_le_hyp_11280 hD)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4 := core_arithmetic_le_of_prime_lem_52 hp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := linear_recurrence_le_lem_110 hK (j := 100) (by norm_num) n h_le_hyp_8436
  have hA : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have h_eq_hyp_2980 : (naturalRadical (n.descFactorial 100) : ℝ) ≤ (naturalRadical (n.descFactorial m) : ℝ) := by
      exact_mod_cast h_integral_hyp_2
    have h_eq_hyp_1048 : (naturalRadical (n.descFactorial m) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1048
    calc (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (naturalRadical (n.descFactorial 100) : ℝ) := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ ≤ (k : ℝ) * (4 : ℝ) ^ b := mul_le_mul_of_nonneg_left (h_eq_hyp_2980.trans h_eq_hyp_1048) core_arithmetic_exists_lem_758
  have hv1 : padicValNat 2 b.factorial ≤ padicValNat 2 (n.descFactorial m) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← padicValNat_dvd_iff_le hD]
    exact pow_padicValNat_dvd.trans hdvd
  have matrix_linear_eq_lem_4296 := padic_val_le_lem_2 hmn'
  have h_log_le_hyp_782 := padic_val_le_lem_18 b
  have hlb := abs_le_lem_40 b
  have hb : b ≤ 2 * m + 2 * Nat.log 2 n + 4 := by omega
  have hln : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    simpa using this
  have h_step_hyp_29220 : (b : ℝ) ≤ Real.logb 2 n * 22 + 4 := by
    have : (b : ℝ) ≤ 2 * m + 2 * (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hb
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h_mem_hyp_3970 : (2 : ℝ) ^ (8 : ℝ) = 256 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h_step_hyp_2602 : (4 : ℝ) ^ b ≤ 256 * (n : ℝ) ^ (44 : ℝ) := by
    calc (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 * b : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n * 44 + 8) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
      _ = 256 * (n : ℝ) ^ (44 : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hnpos, h_mem_hyp_3970]
          ring
  have hsplit : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) = (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have h_eq_hyp_6070 : (n : ℝ) ≤ (n : ℝ) ^ ((109 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h_lt_hyp_1328 : 0 < (n : ℝ) ^ (44 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hmid : (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) ≤ (n : ℝ) ^ (44 : ℝ) * (256 * k) := by
    have h1 := hA.trans (mul_le_mul_of_nonneg_left h_step_hyp_2602 core_arithmetic_exists_lem_758)
    rw [hsplit] at h1
    linarith
  have h_step_hyp_47216 := le_of_mul_le_mul_left hmid h_lt_hyp_1328
  linarith

end Corollaries
