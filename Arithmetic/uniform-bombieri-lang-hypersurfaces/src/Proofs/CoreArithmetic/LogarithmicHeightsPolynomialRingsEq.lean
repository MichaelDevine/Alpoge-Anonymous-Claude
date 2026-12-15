import Proofs.AbelianHeights.LogarithmicHeightsMvpolyPolyLog
import Proofs.CoreArithmetic.ProjectiveHeightsCoreArithmeticEqPart2

namespace Arithmetic2.LogarithmicHeights

open V.EffectiveForm HeightTransfer AbelianHeightsNs264

theorem polynomial_rings_eq_lem_4394 (mono : ProjectiveHeights.IsMvpolyPolyLtPred30) {m : ℕ} (hm : 16 ≤ m) (levels : WittSubspaceNs138 fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → IsMvpolyPolyExistsPred206 G → P G') :
    (IsMvpolyPolyLogHeightExistsPred60 fun g => ack (m + 3) (g + 5)) ∧ (IsMvpolyPolyExistsPred206 fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := ProjectiveHeights.core_arithmetic_eq_lem_19484 hm
  have k' := ProjectiveHeights.core_arithmetic_eq_lem_19484 (hm.trans m.le_succ)
  have hK' : CoreArithmeticNs3170 (ack (m + 1))^[5] := core_arithmetic_le_lem_4616 (by omega)
  have up : ∀ b, jump (ack m)^[5] b ≤ (ack (m + 1))^[5] b := combinatorics_graph_le_lem_828 (by omega) fun _ => le_rfl
  have top : ∀ b, jump (jump (jump (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (combinatorics_graph_le_lem_828 (by omega) (combinatorics_graph_le_lem_828 (by omega) (combinatorics_graph_le_lem_828 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (ProjectiveHeights.norm_le_of_sum_lem_22 _ b)
  have two := ProjectiveHeights.core_arithmetic_le_lem_3328 (m := m) (by omega)
  have le := ProjectiveHeights.core_arithmetic_eq_lem_11036 mono hm
  have mid := hK'.core_arithmetic_le_lem_926 (i := 2) (by norm_num)
  generalize jump (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have artin_galois_mem_lem_526 := hG.core_arithmetic_eq_lem_22326 1 fun _ h => WittSubspaceStruct202 levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 5 n) (hG.core_arithmetic_le_lem_770 (hG.core_arithmetic_le_lem_770 (hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 2 n)
      (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.jump
  have core_arithmetic_eq_lem_16174 := hH.core_arithmetic_eq_lem_22326 0 fun _ h => abs_lt_lem_188 k'.good k'.good.core_arithmetic_le_lem_3312 h k'.witt_subspace_eq_of_mvpoly_poly_lem_350 k'.core_arithmetic_eq_lem_18102
    (artin_galois_mem_lem_526 _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨artin_galois_mem_lem_526.next hG (by norm_num) _ two, core_arithmetic_eq_lem_16174.next hH (by norm_num) _ top,
    (hH.core_arithmetic_eq_lem_22326 1 fun _ h => step _ _ h (core_arithmetic_eq_lem_16174.at hH 1)).next hH (by norm_num) _ top⟩

end Arithmetic2.LogarithmicHeights
