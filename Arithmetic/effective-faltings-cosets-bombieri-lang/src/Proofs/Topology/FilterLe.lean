module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157 Filter

private lemma aux_le_lem_2725 (h_step_27684 : auxDef_6201) {K : ℝ}
    (hK : auxDef_5634 (1 / 4) K) {b : ℤ} (hb : b ≠ 0) {n : ℕ}
    (hn : primeDef_187 ((n.factorial : ℤ) + b).natAbs) (aux_sym_9715 : b.natAbs ≤ n.factorial) :
    (n.factorial : ℝ) ^ 3 ≤ 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10 * (4 ^ 10 : ℝ) ^ n := by
  set m := ((n.factorial : ℤ) + b).natAbs with hm
  have aux_sym_8036 : (n.factorial : ℤ) + b ≠ 0 := fun h =>
    hn.1.ne' (by rw [hm, h]; rfl)
  have h_step_3470 : aux_sym_9553 m ^ 2 ≤ m := h_step_27684 2 m hn
  have h_step_30578 : m ≤ n.factorial + b.natAbs := by simpa using Int.natAbs_add_le (n.factorial : ℤ) b
  have hB : (b.natAbs : ℝ) = |(b : ℝ)| := by push_cast [Nat.cast_natAbs]; rfl
  have aux_sym_9408 : |(b : ℝ)| ≤ n.factorial := by rw [← hB]; exact_mod_cast aux_sym_9715
  have hr : (aux_sym_9553 m : ℝ) ^ 2 ≤ 2 * n.factorial := by
    have : (m : ℝ) ≤ n.factorial + |(b : ℝ)| := by rw [← hB]; exact_mod_cast h_step_30578
    have h2 : ((aux_sym_9553 m : ℕ) : ℝ) ^ 2 ≤ m := by exact_mod_cast h_step_3470
    linarith
  set F : ℝ := (n.factorial : ℝ)
  set B : ℝ := |(b : ℝ)|
  set r : ℝ := (aux_sym_9553 m : ℝ)
  have hF : 0 < F := by positivity
  have hX : 0 ≤ 4 ^ n * B * r := by positivity
  have h_step_21241 : F ^ 8 ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
    calc F ^ 8 ≤ (K * B * (4 ^ n * B * r) ^ (1 + 1 / 4 : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hF.le (hK b n hb aux_sym_8036) 8
      _ = (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 + 1 / 4 : ℝ)) 8, ← Real.rpow_mul hX]
          norm_num
  have h5 : (r ^ 2) ^ 5 ≤ (2 * F) ^ 5 := pow_le_pow_left₀ (by positivity) hr 5
  have key : F ^ 5 * F ^ 3 ≤ F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by
    calc F ^ 5 * F ^ 3 = F ^ 8 := by ring
      _ ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := h_step_21241
      _ = (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (r ^ 2) ^ 5 := by
          rw [← pow_mul, mul_comm 10 n, pow_mul]; ring
      _ ≤ (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (2 * F) ^ 5 := by gcongr
      _ = F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

theorem aux_lem_14724 : auxDef_3553 := by
  rintro h_step_27684 ⟨K, hK⟩ b hb
  set C : ℝ := 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10
  have hC : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 ^ 10 : ℝ)).eventually_lt_const
      (one_div_pos.2 hC)
  refine (Set.finite_lt_nat (max N b.natAbs)).subset fun n hn => ?_
  by_contra hlt
  have h_step_45970 : N ≤ n := le_of_max_le_left (not_lt.1 hlt)
  have aux_sym_9715 : b.natAbs ≤ n.factorial := (le_of_max_le_right (not_lt.1 hlt)).trans n.self_le_factorial
  have h_step_32201 := aux_le_lem_2725 h_step_27684 hK hb hn aux_sym_9715
  have hlt' := hN n h_step_45970
  have hF : (0 : ℝ) < n.factorial := by positivity
  have aux_sym_2568 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_lt_div_iff₀ hF hC, one_mul] at hlt'
  have : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 3 := le_self_pow₀ aux_sym_2568 (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 ^ 10) n]

end AuxNs3019

end
