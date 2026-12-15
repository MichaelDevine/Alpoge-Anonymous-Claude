import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open Arithmetic2.V.SharpForm

namespace CoreArithmeticNs1704

theorem core_arithmetic_le_lem_1860 (A k : ℕ) (hk : k ≤ 6) : 1 + sumDef_256 A 1 + sumDef_256 A k ≤ sumDef_256 A 9 := by
  unfold sumDef_256
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have core_arithmetic_eq_lem_23628 : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h_eq_hyp_32 : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have h_le_hyp_10462 : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem core_arithmetic_le_lem_564 (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + sumDef_256 A 1 + sumDef_256 A k ≤ sumDef_256 A 9 * m * L := by
  have hc := core_arithmetic_le_lem_1860 A k hk
  calc L + sumDef_256 A 1 + sumDef_256 A k ≤ (1 + sumDef_256 A 1 + sumDef_256 A k) * L := by nlinarith
    _ ≤ sumDef_256 A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ sumDef_256 A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end CoreArithmeticNs1704

open CoreArithmeticNs1704 in
theorem core_arithmetic_eq_lem_14494 : CoreArithmeticNs1704 := by
  intro hR hM 𝒢 a β X L J _ hD
  have h_eq_hyp_3882 := (hR ℚ 𝒢 (absDef_278 a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, h_le_hyp_11758, hL, -⟩ := hD
  have hm : 0 < sumDef_10 (a ^ 2 + 1) (absDef_278 a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (absDef_278 a β) (absDef_278 a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, h_le_hyp_4028, -⟩ := h_eq_hyp_3882.2 (absDef_278 a β) (L + sumDef_256 (absDef_278 a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) k ≤ depth a β * L := by
    unfold depth
    exact core_arithmetic_le_lem_564 _ k L _ hk hL hm
  exact ⟨h_le_hyp_4028 6 (hk 6 le_rfl), h_le_hyp_4028 2 (hk 2 (by norm_num))⟩

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
