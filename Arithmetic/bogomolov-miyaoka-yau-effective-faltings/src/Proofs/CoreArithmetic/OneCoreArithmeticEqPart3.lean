import Proofs.CoreArithmetic.OneCardEq546

noncomputable section
namespace Arithmetic2.Flat.One
open Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

namespace CoreArithmeticNs3560

theorem core_arithmetic_eq_lem_20058 (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : computable_eq_lem_26 (t + 1) = 1488 * (t + 2) := by
    simp only [computable_eq_lem_26, wittSubspaceDef_312, wittSubspaceDef_768, wittSubspaceDef_688, wittSubspaceDef_62, wittSubspaceDef_584]
    ring
  have hk : (computable_eq_lem_26 (t + 1) + wittSubspaceDef_62 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [wittSubspaceDef_62]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order wittSubspaceDef_748
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end CoreArithmeticNs3560

open CoreArithmeticNs2094 CoreArithmeticNs3560 in
theorem core_arithmetic_le_lem_4190 : CoreArithmeticNs3560 := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have norm_le_lem_480 : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold wittSubspaceDef_136 artin_galois_eq_lem_56
  rw [core_arithmetic_le_lem_1630, core_arithmetic_eq_lem_20058]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, h_le_hyp_2376, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [h_le_hyp_2376]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic2.Flat.One
