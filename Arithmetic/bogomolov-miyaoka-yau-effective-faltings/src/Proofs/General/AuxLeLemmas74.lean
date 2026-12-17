import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.General.AuxLeLemmas21

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open aux_sym_5167.V.aux_sym_7037

theorem aux_sym_5639 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have aux_sym_4939 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have h_step_8262 : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_step_18467 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ aux_sym_4939
  have h1 : g + 1 ≤ G^[2] g := by have := h.aux_le_lem_9459 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.aux_le_lem_4309 g)
  have aux_sym_8215 : (g + 1) ^ 5 ≤ G^[3] g := h.aux_sym_32 h1 h5
  have h_step_2695 : G g ≤ G^[3] g := h.aux_sym_3857 (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.aux_sym_351 aux_sym_8215 h_step_2695
  have h_step_2583 : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.aux_le_lem_6 hg'
  have h_step_48525 : 1 ≤ G^[5] g := by have := h.aux_le_lem_9459 5 g; omega
  have aux_sym_1264 : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.aux_sym_266 h_step_2583 h_step_48525
  have hgg : g ≤ G^[6] g := h.aux_sym_582 6 g
  have h_step_2931 : g * g ≤ G^[7] g := h.aux_sym_351 hgg hgg
  have aux_sym_7004 : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up h_step_2583 (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.aux_sym_351 h_step_2931 aux_sym_7004
  exact ⟨aux_sym_4939, h_step_8262.trans hm, h_step_18467.trans hm, (h.up aux_sym_1264 (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end aux_sym_5167.AuxNs436.AuxNs2523
