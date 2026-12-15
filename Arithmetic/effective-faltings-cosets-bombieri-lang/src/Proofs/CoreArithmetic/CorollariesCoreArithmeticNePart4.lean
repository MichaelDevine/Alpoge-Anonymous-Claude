module
public import Proofs.LinearRecurrence.CorollariesCoprimeLePred20

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_ne_zero_lem_28 {y q : ℕ} (hq : q ≠ 0) : naturalRadical (y ^ q) = naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow y hq]

private lemma core_arithmetic_le_lem_4918 {y : ℕ} (hy : y ≠ 0) : naturalRadical y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma core_arithmetic_le_lem_1692 (y : ℕ) : 1 ≤ naturalRadical y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma core_arithmetic_lt_lem_720 {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have h_step_hyp_55360 : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have h_step_hyp_17542 : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le h_step_hyp_55360) h_step_hyp_17542
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem abs_ne_zero_lem_72 : IsLinearRecurrenceEqPred112 := by
  intro κ C hR g hg k N y q hcop h_step_hyp_27402 hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have val_fld_4070 : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N val_fld_4070 hcop h_step_hyp_27402
  rw [hN, core_arithmetic_ne_zero_lem_28 hq.ne'] at hb
  have h_le_hyp_5800 : y ^ q ≤ C g k * naturalRadical y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * naturalRadical y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (core_arithmetic_le_lem_1692 y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (core_arithmetic_le_lem_4918 hy0) _))
  exact (core_arithmetic_lt_lem_720 hy (h_le_hyp_5800.trans hle)).le

end Corollaries
