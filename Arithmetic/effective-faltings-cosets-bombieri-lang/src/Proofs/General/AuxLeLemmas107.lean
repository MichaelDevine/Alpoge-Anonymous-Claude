module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

private theorem aux_le_lem_2284 (h_step_27684 : auxDef_6201) {a : ℕ} (ha : 2 ≤ a)
    {b : ℤ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : primeDef_187 ((a : ℤ) ^ n + b).natAbs)
    (h_step_3470 : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 4)) ≤ auxDef_4907 ((a : ℤ) ^ n + b)) :
    (a : ℝ) ^ n ≤ ((1 + |(b : ℝ)|) / c ^ 2) ^ 2 := by
  set t : ℝ := (a : ℝ) ^ ((n : ℝ) / 4) with ht
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have aux_sym_799 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
  have aux_sym_5406 (k : ℕ) : t ^ k = (a : ℝ) ^ ((n : ℝ) / 4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  have h4 : (a : ℝ) ^ n = t ^ 4 := by
    rw [aux_sym_5406, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : c * t ^ 3 ≤ auxDef_4907 ((a : ℤ) ^ n + b) := by
    convert h_step_3470 using 3
    rw [aux_sym_5406]
    congr 1
    push_cast
    ring
  have hsq : (auxDef_4907 ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) := by
    have hle : (auxDef_4907 ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ (((a : ℤ) ^ n + b).natAbs : ℝ) := by
      exact_mod_cast h_step_27684 2 _ hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hle
    push_cast at hle
    have hb := abs_add_le ((a : ℝ) ^ n) (b : ℝ)
    rw [abs_of_nonneg (pow_nonneg ha0 n), h4] at hb
    rw [h4] at hle
    nlinarith [abs_nonneg (b : ℝ), one_le_pow₀ (n := 4) aux_sym_799]
  have aux_sym_4785 : 0 < t ^ 4 := by positivity
  have hct : c ^ 2 * t ^ 2 ≤ 1 + |(b : ℝ)| := by
    have aux_sym_10106 : (c * t ^ 3) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) :=
      (pow_le_pow_left₀ (by positivity) h3 2).trans hsq
    have : t ^ 4 * (c ^ 2 * t ^ 2) ≤ t ^ 4 * (1 + |(b : ℝ)|) := by nlinarith
    exact le_of_mul_le_mul_left this aux_sym_4785
  have aux_sym_4050 : t ^ 2 ≤ (1 + |(b : ℝ)|) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [h4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) aux_sym_4050 2

theorem aux_lem_808 : auxDef_9312 := by
  intro h_step_27684 h_step_3470 a ha b hb
  obtain ⟨c, hc, hbound⟩ := h_step_3470 a ha b hb (1 / 4) (by norm_num)
  refine (Set.finite_Iic ⌈((1 + |(b : ℝ)|) / c ^ 2) ^ 2⌉₊).subset fun n hn => ?_
  have aux_sym_8036 : (a : ℤ) ^ n + b ≠ 0 := Int.natAbs_pos.mp hn.1
  have hle := aux_le_lem_2284 h_step_27684 ha hc hn (hbound n aux_sym_8036)
  have hlt : (n : ℝ) < (a : ℝ) ^ n :=
    calc (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ (a : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by exact_mod_cast ha) n
  exact Nat.cast_le.mp ((hlt.trans_le hle).le.trans (Nat.le_ceil _))

end AuxNs3019
