module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_eq_lem_890 (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma aux_le_lem_1635 (h_step_3470 : auxDef_6523) {L F : ℕ} (hL : 0 < L) :
    aux_sym_9553 ((L * F * 2) ^ 2 * 5) ≤ 10 * L * aux_sym_9553 F := by
  obtain ⟨hmul, aux_sym_5406, hle, -⟩ := h_step_3470
  calc aux_sym_9553 ((L * F * 2) ^ 2 * 5) ≤ aux_sym_9553 ((L * F * 2) ^ 2) * aux_sym_9553 5 := hmul _ _
    _ = aux_sym_9553 (L * F * 2) * aux_sym_9553 5 := by rw [aux_sym_5406 _ 2 two_pos]
    _ ≤ aux_sym_9553 L * aux_sym_9553 F * aux_sym_9553 2 * aux_sym_9553 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * aux_sym_9553 F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * aux_sym_9553 F := by ring

theorem aux_lem_11702 : auxDef_6054 := by
  intro h_step_3470 h_step_5182 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have aux_sym_7299 : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have aux_sym_8526 : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := h_step_5182 (m + 1)
    rw [aux_eq_lem_890] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ aux_sym_8526 (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have aux_sym_8786 : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have h_step_28395 : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 aux_sym_8786)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : auxDef_4907 q ≤ 30 * F * aux_sym_9553 F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd aux_sym_8786)
      convert h using 1
      push_cast
      ring
    have h_step_23624 : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc auxDef_4907 q = aux_sym_9553 q.natAbs := rfl
      _ ≤ aux_sym_9553 ((L * F * 2) ^ 2 * 5) := h_step_3470.2.2.2 _ _ h_step_23624 (by positivity)
      _ ≤ 10 * L * aux_sym_9553 F := aux_le_lem_1635 h_step_3470 hL
      _ ≤ 10 * (3 * F) * aux_sym_9553 F := by gcongr
      _ = 30 * F * aux_sym_9553 F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (auxDef_4907 q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (auxDef_4907 q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * aux_sym_9553 F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast h_step_28395
    _ = 4 * K * (30 * (F : ℝ) * aux_sym_9553 F) ^ (1 + ε) := by push_cast; ring

end AuxNs3019
