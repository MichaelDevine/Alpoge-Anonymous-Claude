import Proofs.General.AuxModule145

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167

private lemma aux_le_lem_2194 (j : ℕ) (hj : 2 ≤ j) : 4 ≤ auxDef_1745 j ∧ 86 * j + 11 ≤ 11 *
    (2 * auxDef_1745 j + 5) := by
  unfold auxDef_1745
  omega

private lemma aux_le_lem_6659 (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ auxDef_1745 j := Nat.pow_le_pow_right (by norm_num) (aux_le_lem_2194 j hj).1

private lemma aux_le_lem_6641 (j : ℕ) : (aux_decl_356 j + 2) ^ 3 * (auxDef_9395 j + 1) ≤ size j := by
  unfold size auxDef_5837
  omega

theorem aux_decl_430 : auxDef_13270 := by
  intro j hj
  have hL := (aux_le_lem_2194 j hj).2
  have hm := aux_le_lem_6659 j hj
  have aux_sym_2965 := aux_le_lem_6641 j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AuxNs4035 auxDef_9395 auxDef_2848 aux_sym_303 aux_decl_356
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * auxDef_1745 j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold aux_sym_303
    omega
  · have hr : 3 * aux_decl_356 j + 5 ≤ (aux_decl_356 j + 2) ^ 3 := by
      generalize aux_decl_356 j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (aux_decl_356 j + 2) ^ 3 ≤ (aux_decl_356 j + 2) ^ 3 * (auxDef_9395 j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ auxDef_9395 j + 1 := by
      unfold auxDef_9395 aux_sym_303
      nlinarith
    have : auxDef_9395 j + 1 ≤ (aux_decl_356 j + 2) ^ 3 * (auxDef_9395 j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end aux_sym_4781.AuxNs2032.AuxNs5978
