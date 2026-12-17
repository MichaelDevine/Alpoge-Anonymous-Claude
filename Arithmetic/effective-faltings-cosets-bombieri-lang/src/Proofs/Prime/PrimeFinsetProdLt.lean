module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_lt_lem_935 (m : ℕ) : 0 < aux_sym_9553 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma aux_lem_29229 {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : aux_sym_9553 m ∣ aux_sym_9553 n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

private lemma of_prime_lem_16 {m P : ℕ} (hm : 0 < m) (hP : 0 < P)
    (h : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ^ 2 ∣ m → l ∣ P) : auxDef_3499 2 (m * P ^ 2) := by
  refine ⟨by positivity, fun l hl hlm => ?_⟩
  by_cases h_step_26212 : l ∣ P
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h_step_26212 2) m
  · have hl' : l ∣ m := (hl.dvd_mul.1 hlm).resolve_right fun h' => h_step_26212 (hl.dvd_of_dvd_pow h')
    by_cases hsq : l ^ 2 ∣ m
    · exact Dvd.dvd.mul_right hsq _
    · exact absurd (h l hl hl' hsq) h_step_26212

theorem aux_lem_3639 : auxDef_9235 := by
  intro h_step_27684 h_step_3470 hfin
  set P := ∏ p ∈ hfin.toFinset, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hfin.mem_toFinset.1 hp).1.pos
  obtain ⟨c, hc, hcF⟩ := h_step_3470 (1 / 4) (by norm_num)
  have key (n : ℕ) (hn : 1 ≤ n) : c ^ 4 * (Nat.fib n : ℝ) ≤ (P : ℝ) ^ 4 := by
    have hm : 0 < Nat.fib n := Nat.fib_pos.2 hn
    have h_step_44034 : auxDef_3499 2 (Nat.fib n * P ^ 2) := of_prime_lem_16 hm hP fun l hl hlm hsq =>
      Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨hl, n, hlm, hsq⟩)
    have hle : aux_sym_9553 (Nat.fib n) ^ 2 ≤ Nat.fib n * P ^ 2 :=
      (Nat.pow_le_pow_left (Nat.le_of_dvd (aux_lt_lem_935 _)
        (aux_lem_29229 (dvd_mul_right _ _) h_step_44034.1.ne')) 2).trans (h_step_27684 2 _ h_step_44034)
    have hle' : ((aux_sym_9553 (Nat.fib n) : ℕ) : ℝ) ^ 2 ≤ (Nat.fib n : ℝ) * (P : ℝ) ^ 2 := by
      exact_mod_cast hle
    have aux_sym_8976 := hcF n hn
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at aux_sym_8976
    have hx : ((Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (Nat.fib n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hm' : (0 : ℝ) < (Nat.fib n : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hm'
    calc (Nat.fib n : ℝ) ^ 2 * (c ^ 4 * Nat.fib n)
        = (c * (Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by rw [mul_pow, hx]; ring
      _ ≤ ((aux_sym_9553 (Nat.fib n) : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) aux_sym_8976 4
      _ = (((aux_sym_9553 (Nat.fib n) : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.fib n : ℝ) * (P : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
      _ = (Nat.fib n : ℝ) ^ 2 * (P : ℝ) ^ 4 := by ring
  set N := ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ + 1
  have hN : (P : ℝ) ^ 4 / c ^ 4 < Nat.fib (N + 2) := by
    calc (P : ℝ) ^ 4 / c ^ 4 ≤ ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ := Nat.le_ceil _
      _ < N := by simp [N]
      _ ≤ Nat.fib (N + 2) := by exact_mod_cast Nat.fib_add_two_strictMono.id_le N
  rw [div_lt_iff₀ (by positivity), mul_comm] at hN
  linarith [key (N + 2) (by omega)]

end AuxNs3019
