import Proofs.General.AuxLemmas648

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

private lemma aux_lt_lem_87 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma aux_le_lem_3159 (n : ℕ) : 2 ^ ack 4 n ≤ ack 4 (n + 1) := by
  have hs : ack 4 (n + 1) = ack 3 (ack 4 n) := ack_succ_succ 3 n
  rw [hs, ack_three]
  have h1 : 1 ≤ 2 ^ ack 4 n := Nat.one_le_two_pow
  have h2 : 2 ^ (ack 4 n + 3) = 8 * 2 ^ ack 4 n := by rw [pow_add]; ring
  omega

private lemma aux_le_lem_2992 (n : ℕ) : 2 ^ 2 ^ (n + 1) ≤ ack 4 (n + 2) := by
  have h1 : 2 ^ (n + 1) ≤ ack 4 (n + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (lt_ack_right 4 n)).trans (aux_le_lem_3159 n)
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans (aux_le_lem_3159 (n + 1))

private lemma aux_le_lem_507 (g : ℕ) :
    4 + (g * (g + 1) + 1) * g ≤ 2 ^ 2 ^ (g + 3) := by
  have hg : g + 1 ≤ 2 ^ g := aux_lt_lem_87 g
  have h1 : 4 + (g * (g + 1) + 1) * g ≤ 4 * (g + 1) ^ 3 := by
    nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have h2 : 2 ^ (g + 3) = 8 * 2 ^ g := by rw [pow_add]; ring
  have h3 : 3 * g + 2 ≤ 2 ^ (g + 3) := by omega
  calc 4 + (g * (g + 1) + 1) * g ≤ 4 * (g + 1) ^ 3 := h1
    _ ≤ 4 * (2 ^ g) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hg 3)
    _ = 2 ^ (3 * g + 2) := by ring
    _ ≤ 2 ^ 2 ^ (g + 3) := Nat.pow_le_pow_right (by norm_num) h3

private lemma aux_le_lem_3482 (g : ℕ) :
    16 * (2 * (g + 1).factorial) ^ g ≤ 2 ^ (4 + (g * (g + 1) + 1) * g) := by
  have hf : (g + 1).factorial ≤ (2 ^ g) ^ (g + 1) :=
    (Nat.factorial_le_pow (g + 1)).trans (Nat.pow_le_pow_left (aux_lt_lem_87 g) _)
  have h2 : 2 * (g + 1).factorial ≤ 2 ^ (g * (g + 1) + 1) :=
    calc 2 * (g + 1).factorial ≤ 2 * (2 ^ g) ^ (g + 1) := Nat.mul_le_mul_left 2 hf
      _ = 2 ^ (g * (g + 1) + 1) := by rw [← pow_mul]; ring
  calc 16 * (2 * (g + 1).factorial) ^ g ≤ 16 * (2 ^ (g * (g + 1) + 1)) ^ g :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h2 g)
    _ = 2 ^ (4 + (g * (g + 1) + 1) * g) := by rw [← pow_mul]; ring

private lemma aux_le_lem_7745 (g M : ℕ) :
    16 * (2 * (g + 1).factorial) ^ g ≤ ack 4 (g + M + 5) := by
  have h1 : 4 + (g * (g + 1) + 1) * g ≤ ack 4 (g + 4) :=
    (aux_le_lem_507 g).trans (aux_le_lem_2992 (g + 2))
  calc 16 * (2 * (g + 1).factorial) ^ g ≤ 2 ^ (4 + (g * (g + 1) + 1) * g) :=
        aux_le_lem_3482 g
    _ ≤ 2 ^ ack 4 (g + 4) := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ ack 4 (g + 4 + 1) := aux_le_lem_3159 (g + 4)
    _ ≤ ack 4 (g + M + 5) := ack_mono_right 4 (by omega)

theorem aux_lem_4518 : auxDef_13292 := by
  unfold auxDef_13292
  intro g M
  unfold auxDef_13551
  have hF : (0 : ℝ) < 2 * ((g + 1).factorial : ℝ) := by positivity
  have key : (16 : ℝ) * (2 * ((g + 1).factorial : ℝ)) ^ g ≤ (ack 4 (g + M + 5) : ℝ) := by
    exact_mod_cast aux_le_lem_7745 g M
  calc (1 : ℝ) = 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g *
        (16 * (2 * ((g + 1).factorial : ℝ)) ^ g) := by
        rw [one_div_pow]; field_simp
    _ ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (ack 4 (g + M + 5) : ℝ) := by
        gcongr

end aux_sym_5167.aux_sym_6953

