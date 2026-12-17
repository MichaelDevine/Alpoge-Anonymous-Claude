import Proofs.WittVector.WittMvpolyMatrix60

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380

theorem aux_le_lem_10353 (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (h_step_11340 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have aux_sym_10106 : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h_step_21241 : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ aux_sym_10106
      _ = S ^ 8 := by ring
  omega

theorem aux_lem_27354 : auxDef_13286 := by
  intro N q d t u _ _
  simp only [auxDef_7079, aux_sym_825]
  refine aux_le_lem_10353 _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end aux_sym_4781.AuxNs4098.AuxNs2724
