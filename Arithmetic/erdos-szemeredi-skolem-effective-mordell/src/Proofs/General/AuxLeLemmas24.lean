import Proofs.General.AuxLemmas648

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654

private theorem aux_le_lem_4328 (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem aux_le_lem_8405 (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have h_step_46063 : max b' 1 ≤ A := max_le hb' (by omega)
  have h_step_47387 : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (aux_le_lem_4328 _ _).trans (Nat.mul_le_mul_left _ ((aux_le_lem_4328 _ _).trans
      (Nat.mul_le_mul_left _ (aux_le_lem_4328 _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem aux_lem_20219 : auxDef_3385 := by
  intro h_step_5414 aux_sym_5406 hz h_step_34581 hframe r k m aux_sym_9554 h_step_21805 hr hm h_step_15150 h_step_9096 g
  have aux_sym_9466 : ack 4 (g + 5) ≤ auxDef_13551 r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ auxDef_13551 r g :=
    le_trans (by norm_num)
      ((h_step_5414 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans aux_sym_9466))
  calc auxDef_8709 k m auxDef_7824 auxDef_1384
          (fun g => auxDef_1986 g (auxDef_3654 g)) (fun _ => 4) (fun _ => 12) aux_sym_9554 h_step_21805 g
      ≤ auxDef_13551 r g ^ 19 :=
        aux_le_lem_8405 _ _ _ _ _ _ _ hA ((hz g).trans aux_sym_9466) ((h_step_34581 g).trans aux_sym_9466)
          ((hframe g).trans aux_sym_9466) (hm g) (h_step_15150 g) (h_step_9096 g)
    _ ≤ auxDef_13551 r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ auxDef_13551 (r + 15) g := aux_sym_5406 r (g + 5) (auxDef_13551 r g) 5 le_rfl

end aux_sym_5167.aux_sym_6953

