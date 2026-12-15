module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_eq_lem_1216 (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma core_arithmetic_le_lem_1132 (h_integral_hyp_2 : IsPolynomialRingsNeZeroPred26) {L F : ℕ} (hL : 0 < L) :
    naturalRadical ((L * F * 2) ^ 2 * 5) ≤ 10 * L * naturalRadical F := by
  obtain ⟨hmul, deriv_coeff_nat_deg_le_lem_6, hle, -⟩ := h_integral_hyp_2
  calc naturalRadical ((L * F * 2) ^ 2 * 5) ≤ naturalRadical ((L * F * 2) ^ 2) * naturalRadical 5 := hmul _ _
    _ = naturalRadical (L * F * 2) * naturalRadical 5 := by rw [deriv_coeff_nat_deg_le_lem_6 _ 2 two_pos]
    _ ≤ naturalRadical L * naturalRadical F * naturalRadical 2 * naturalRadical 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * naturalRadical F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * naturalRadical F := by ring

theorem core_arithmetic_exists_lem_482 : IsPolynomialRingsLtPred74 := by
  intro h_integral_hyp_2 h_step_hyp_5914 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have val_fld_4420 : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have coreArithmeticDef_2274 : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := h_step_hyp_5914 (m + 1)
    rw [core_arithmetic_eq_lem_1216] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ coreArithmeticDef_2274 (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have matrix_linear_mem_lem_2216 : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have h_le_hyp_7930 : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 matrix_linear_mem_lem_2216)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : coreArithmeticDef_1038 q ≤ 30 * F * naturalRadical F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd matrix_linear_mem_lem_2216)
      convert h using 1
      push_cast
      ring
    have h_dvd_hyp_110 : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc coreArithmeticDef_1038 q = naturalRadical q.natAbs := rfl
      _ ≤ naturalRadical ((L * F * 2) ^ 2 * 5) := h_integral_hyp_2.2.2.2 _ _ h_dvd_hyp_110 (by positivity)
      _ ≤ 10 * L * naturalRadical F := core_arithmetic_le_lem_1132 h_integral_hyp_2 hL
      _ ≤ 10 * (3 * F) * naturalRadical F := by gcongr
      _ = 30 * F * naturalRadical F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (coreArithmeticDef_1038 q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (coreArithmeticDef_1038 q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * naturalRadical F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast h_le_hyp_7930
    _ = 4 * K * (30 * (F : ℝ) * naturalRadical F) ^ (1 + ε) := by push_cast; ring

end Corollaries
