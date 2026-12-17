module
public import Proofs.Polynomial.PolyPrimeLog5

public section

namespace AuxNs3019.AuxNs6292

open aux_sym_4157

private theorem aux_le_lem_5851 (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 1 + 1) := Nat.fib_le_fib_succ
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.fib_add_two, pow_succ]
    omega

private theorem aux_le_lem_10345 {m y : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ^ 2 ∣ m → p ≤ y) : aux_sym_9553 m ^ 2 ≤ m * 4 ^ y := by
  set P := Nat.gcd m (primorial y) with hP
  have hP0 : 0 < P := Nat.gcd_pos_of_pos_left _ hm
  have h_step_27684 : auxDef_3499 2 (m * P) := by
    refine ⟨by positivity, fun l hl hlm => ?_⟩
    have hl' : l ∣ m := (hl.dvd_mul.1 hlm).elim id fun h' => h'.trans (Nat.gcd_dvd_left _ _)
    by_cases hsq : l ^ 2 ∣ m
    · exact hsq.mul_right _
    · rw [sq]
      refine mul_dvd_mul hl' (Nat.dvd_gcd hl' (Finset.dvd_prod_of_mem _ ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (h l hl hl' hsq)), hl⟩
  calc aux_sym_9553 m ^ 2 ≤ aux_sym_9553 (m * P) ^ 2 :=
        Nat.pow_le_pow_left (aux_lem_12870.2.2.2 _ _ (dvd_mul_right _ _) h_step_27684.1.ne') 2
    _ ≤ m * P := aux_lem_15405 2 _ h_step_27684
    _ ≤ m * 4 ^ y := Nat.mul_le_mul_left m
        ((Nat.gcd_le_right _ (primorial_pos y)).trans (primorial_le_four_pow y))

theorem aux_lem_18876 : logDef_18 := by
  intro K hK y n hn
  by_contra hcon
  have hF : 0 < Nat.fib n := Nat.fib_pos.2 (by omega)
  have h_step_3470 := aux_le_lem_10345 (y := y) hF fun p hp h1 h2 => not_lt.1 fun h3 => hcon ⟨p, hp, h3, h1, h2⟩
  have aux_sym_8976 : 2 ^ (39 + 4 * Nat.log 2 K + 5 * y) ≤ Nat.fib n :=
    (aux_le_lem_5851 _).trans (Nat.fib_mono (by omega))
  have h_step_38824 := hK n (by omega)
  generalize Nat.fib n = F at hF h_step_3470 aux_sym_8976 h_step_38824
  generalize aux_sym_9553 F = R at h_step_3470 h_step_38824
  have aux_sym_10106 : (F ^ 2) ^ 6 ≤ (4 * K) ^ 6 * (30 * F * R) ^ 7 := by
    have h1 := pow_le_pow_left₀ (by positivity) h_step_38824 6
    rw [mul_pow (4 * (K : ℝ)), ← Real.rpow_natCast (_ ^ (1 + 1 / (((5 : ℕ) : ℝ) + 1))),
      ← Real.rpow_mul (by positivity), show (1 + 1 / (((5 : ℕ) : ℝ) + 1)) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hK2 : K ≤ 2 ^ (Nat.log 2 K + 1) := (Nat.lt_pow_succ_log_self (by norm_num) K).le
  have h3 : F ^ 21 * F ^ 3 ≤ F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
    calc F ^ 21 * F ^ 3 = ((F ^ 2) ^ 6) ^ 2 := by ring
      _ ≤ ((4 * K) ^ 6 * (30 * F * R) ^ 7) ^ 2 := Nat.pow_le_pow_left aux_sym_10106 2
      _ = (4 * K) ^ 12 * 30 ^ 14 * F ^ 14 * (R ^ 2) ^ 7 := by ring
      _ ≤ (4 * 2 ^ (Nat.log 2 K + 1)) ^ 12 * 32 ^ 14 * F ^ 14 * (F * 4 ^ y) ^ 7 := by gcongr; norm_num
      _ = F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
        rw [show (4 : ℕ) ^ y = 2 ^ y * 2 ^ y from mul_pow 2 2 y]
        ring
  have h4 := (Nat.pow_le_pow_left aux_sym_8976 3).trans (Nat.le_of_mul_le_mul_left h3 (by positivity))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at h4
  omega

end AuxNs3019.AuxNs6292
