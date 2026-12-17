module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace AuxNs3019.AuxNs3294.AuxNs4923
open aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_3376 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, h_step_14142, h_step_256, -, -, h_step_21305, -⟩ := aux_lem_6251 G aux_sym_5952.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (h_step_256 g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (h_step_14142 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (h_step_14142 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have aux_sym_10106 := h_step_14142 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have h_step_25839 := h_step_14142 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := h_step_14142 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) h_step_25839.2.1
  have h_step_21241 := h_step_14142 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have h_step_46337 := h_step_14142 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up aux_sym_10106.2.1 (by norm_num)) h_step_21241.2.1
  have h_step_42554 := (h_step_14142 9 g _ _ h_step_46337.1 h_step_46337.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (h_step_21305 1 (by norm_num) g).trans (by simpa using aux_sym_5952.2 g)
  exact ⟨(up aux_sym_10106.2.1 (by norm_num)).trans hJ', (up h_step_42554 (by norm_num)).trans hJ'⟩

end AuxNs3019.AuxNs3294.AuxNs4923
