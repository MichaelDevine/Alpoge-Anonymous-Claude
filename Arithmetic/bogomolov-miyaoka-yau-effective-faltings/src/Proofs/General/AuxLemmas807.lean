module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace AuxNs3019.AuxNs3294.AuxNs1310
open aux_sym_5167.V.aux_sym_7037

def aux_sym_4085 (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem aux_sym_2227 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * aux_sym_4085 (n * m) c g ≤ G' (g + n) := by
  have hG := aux_sym_5952.1
  have hL : Lift G G' := AuxNs156.lift (i := 0) aux_sym_5952
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have aux_sym_5406 : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.aux_sym_3857 (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.aux_sym_582 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.aux_sym_582 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.aux_le_lem_2123 b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans aux_sym_5406
  have hN : n * m ≤ G^[2] b := hG.aux_sym_351 hn1 hm1
  have aux_sym_3668 : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.aux_sym_32 aux_sym_5406 h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.aux_sym_351 aux_sym_3668 (hG.up hg1 (by norm_num)))
  have h_step_8279 : c + 1 ≤ G^[4] b := hG.aux_sym_266 hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.aux_sym_32 h_step_8279 (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.aux_sym_266 hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.aux_sym_1341 hg2
  have h_step_29065 : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.aux_sym_351 (hG.up hg2 (by norm_num)) hcg
  have h_step_6836 : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.aux_sym_351 h_step_29065 (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.aux_sym_32 hN (hG.up h2 (by norm_num))
  have h_step_16116 : 2 ^ (n * m) ≤ G^[3] b := hG.aux_sym_1341 hN
  have aux_sym_9466 : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.aux_sym_351 hN2 h_step_16116
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.aux_sym_32 h_step_6836 (hG.up hN (by norm_num))
  have h_step_8663 : aux_sym_4085 (n * m) c g ≤ G^[9] b := hG.aux_sym_351 (hG.up aux_sym_9466 (by norm_num)) hBN
  have hT : n * m * aux_sym_4085 (n * m) c g ≤ G^[10] b := hG.aux_sym_351 (hG.up hN (by norm_num)) h_step_8663
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end AuxNs3019.AuxNs3294.AuxNs1310
