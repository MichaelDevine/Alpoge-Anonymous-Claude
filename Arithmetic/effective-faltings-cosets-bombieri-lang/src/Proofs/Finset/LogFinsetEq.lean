module
public import Proofs.Computability.PrimeCoprimeLog

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_eq_lem_510 {y q : ℕ} (hq : q ≠ 0) : aux_sym_9553 (y ^ q) = aux_sym_9553 y := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_pow y hq]

private lemma aux_le_lem_7633 {y : ℕ} (hy : y ≠ 0) : aux_sym_9553 y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma aux_le_lem_2475 (y : ℕ) : 1 ≤ aux_sym_9553 y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_lt_lem_26 {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have h_step_49017 : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have h_step_15471 : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le h_step_49017) h_step_15471
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem aux_lem_6885 : logDef_73 := by
  intro κ C hR g hg k N y q hcop h_step_24235 hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have aux_sym_6804 : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N aux_sym_6804 hcop h_step_24235
  rw [hN, aux_eq_lem_510 hq.ne'] at hb
  have h_step_20824 : y ^ q ≤ C g k * aux_sym_9553 y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * aux_sym_9553 y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (aux_le_lem_2475 y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (aux_le_lem_7633 hy0) _))
  exact (log_lt_lem_26 hy (h_step_20824.trans hle)).le

end AuxNs3019
