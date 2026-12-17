import Proofs.NumberField.NumberFieldFinrankLog12

namespace aux_sym_5167.AuxNs1036

private theorem aux_le_lem_5964 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem aux_le_lem_8808 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    auxDef_11820 d n L ≤ auxDef_11820 d n L' := by
  unfold auxDef_11820 auxDef_4299
  exact Nat.mul_le_mul_left _ (by omega)

private theorem aux_lt_lem_1284 (d n L : ℕ) : L < auxDef_11820 d n L := by
  unfold auxDef_11820 auxDef_4299
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem aux_le_lem_3945 (h_step_49494 : auxDef_4713) (d L : ℕ) :
    (auxDef_12947 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + auxDef_10055 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (h_step_49494 d L)

private theorem aux_le_lem_1460 (h_step_48224 : auxDef_470) (h_step_49494 : auxDef_4713) (n d L : ℕ) :
    auxDef_1145 d n 0 L ≤ 2 ^ 2 ^ (L + auxDef_10055 d) := by
  have h : auxDef_1145 d n 0 L ≤ auxDef_12947 d L := by
    rw [auxDef_1145]
    exact h_step_48224 d _ _ (aux_le_lem_5964 (Nat.le_add_right L (8 * (d + 3))))
  calc auxDef_1145 d n 0 L ≤ auxDef_12947 d L + 2 := by omega
    _ ≤ (auxDef_12947 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := h_step_49494 d L

private theorem aux_le_lem_560 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_step_5812 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_lem_2266 : auxDef_5349 := by
  intro h_step_48224 h_step_49494 d n s
  induction s with
  | zero =>
    intro L
    have h := aux_lt_lem_1284 d n (L + (0 + 1) * auxDef_10055 d)
    exact (aux_le_lem_1460 h_step_48224 h_step_49494 n d L).trans (aux_le_lem_5964 (by omega))
  | succ s ih =>
    intro L
    have h_step_5485 : L + auxDef_10055 d + (s + 1) * auxDef_10055 d = L + (s + 1 + 1) * auxDef_10055 d := by
      ring
    have h_step_17163 := ih (L + auxDef_10055 d)
    rw [h_step_5485] at h_step_17163
    have h_step_3341 : L + auxDef_10055 d ≤ L + (s + 1 + 1) * auxDef_10055 d := by nlinarith
    have h_step_33213 := aux_lt_lem_1284 d n (L + (s + 1 + 1) * auxDef_10055 d)
    rw [auxDef_1145]
    exact aux_le_lem_560 (aux_le_lem_5964 (aux_le_lem_8808 d n (by omega)))
      ((aux_le_lem_3945 h_step_49494 d L).trans (aux_le_lem_5964 (by omega))) h_step_17163

end aux_sym_5167.AuxNs1036
