import Proofs.NumberField.NumberFieldFinrankLogEq

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306

namespace AuxNs6109

theorem aux_eq_lem_12926 (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : aux_decl_250 (t + 1) = 1488 * (t + 2) := by
    simp only [aux_decl_250, auxDef_3824, auxDef_10092, auxDef_8804, auxDef_716, auxDef_7654]
    ring
  have hk : (aux_decl_250 (t + 1) + auxDef_716 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [auxDef_716]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order auxDef_9730
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end AuxNs6109

open AuxNs3610 AuxNs6109 in
theorem aux_lem_20245 : AuxNs6109 := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have aux_sym_4352 : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold auxDef_1331 aux_sym_177
  rw [aux_eq_lem_3907, aux_eq_lem_12926]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, h_step_8728, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [h_step_8728]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end aux_sym_5167.Flat.One
