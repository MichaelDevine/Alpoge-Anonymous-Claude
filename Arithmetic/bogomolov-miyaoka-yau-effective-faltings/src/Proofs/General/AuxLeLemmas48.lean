import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open aux_sym_5167.V.AuxNs1303

namespace AuxNs2917

theorem aux_le_lem_2781 (A k : ℕ) (hk : k ≤ 6) : 1 + aux_sym_4185 A 1 + aux_sym_4185 A k ≤ aux_sym_4185 A 9 := by
  unfold aux_sym_4185
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have aux_sym_10106 : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h_step_256 : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have h_step_37326 : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem aux_le_lem_754 (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + aux_sym_4185 A 1 + aux_sym_4185 A k ≤ aux_sym_4185 A 9 * m * L := by
  have hc := aux_le_lem_2781 A k hk
  calc L + aux_sym_4185 A 1 + aux_sym_4185 A k ≤ (1 + aux_sym_4185 A 1 + aux_sym_4185 A k) * L := by nlinarith
    _ ≤ aux_sym_4185 A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ aux_sym_4185 A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end AuxNs2917

open AuxNs2917 in
theorem aux_lem_18770 : AuxNs2917 := by
  intro hR hM 𝒢 a β X L J _ hD
  have h_step_21980 := (hR ℚ 𝒢 (auxDef_6511 a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, h_step_42221, hL, -⟩ := hD
  have hm : 0 < aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (auxDef_6511 a β) (auxDef_6511 a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, h_step_14730, -⟩ := h_step_21980.2 (auxDef_6511 a β) (L + aux_sym_4185 (auxDef_6511 a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) k ≤ depth a β * L := by
    unfold depth
    exact aux_le_lem_754 _ k L _ hk hL hm
  exact ⟨h_step_14730 6 (hk 6 le_rfl), h_step_14730 2 (hk 2 (by norm_num))⟩

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
