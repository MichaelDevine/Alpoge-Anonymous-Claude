module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6300
open aux_sym_5167.V.aux_sym_7037

theorem aux_sym_5639 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : aux_sym_8606 G := aux_sym_5952.1
  have hL : Lift G G' := AuxNs156.lift (i := 0) aux_sym_5952
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.aux_sym_3857 le_rfl (by omega)
  have aux_sym_4030 : G^[3] g ≤ G^[4] g := h.aux_sym_3857 (by norm_num) le_rfl
  refine ⟨(h.aux_sym_117 g).le, h.aux_sym_3857 (i := 1) (by norm_num) le_rfl, aux_sym_4030, h.aux_le_lem_6 le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.aux_le_lem_9459 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.aux_le_lem_9459 1 g; omega
    have := h.up (h.aux_sym_351 h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have aux_sym_10106 : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.aux_le_lem_7996 (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans aux_sym_10106
  · have := h.aux_le_lem_9459 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.aux_le_lem_9459 4 g; omega
    exact hL.le (h.aux_sym_351 h2 le_rfl) (by norm_num)
  · exact hL.le (h.aux_sym_351 (h.aux_sym_582 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.aux_sym_3857 (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.aux_sym_582 i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.aux_sym_351 hA hB
    have h_step_35913 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.aux_sym_351 hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.aux_sym_266 (hmono 3) (hd 3)
    have h_step_39906 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.aux_le_lem_6 hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.aux_sym_266 h_step_35913 h_step_39906
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.aux_le_lem_9459 7 (g + d); omega
    exact hL.le (h.aux_sym_351 hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.aux_sym_582 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.aux_sym_266 (hmono 6) hd
    have h_step_39906 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.aux_le_lem_6 hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.aux_sym_582 8 (g + d))
    exact hL.le (h.aux_sym_351 hg h_step_39906) (by norm_num)

end AuxNs3019.AuxNs3294.AuxNs6300
