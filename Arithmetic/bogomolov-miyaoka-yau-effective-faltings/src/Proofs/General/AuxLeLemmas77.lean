module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4794
open aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_10398 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_step_48755, hj⟩ := aux_sym_5952
  obtain ⟨-, -, -, hmono, -, -, -, -, h_step_36199, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G h_step_48755
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ aux_sym_1727 G b' := h_step_36199 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem aux_le_lem_1876 {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := aux_sym_5952.1
  have hG' := hJ'.1
  have aux_sym_5406 : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.aux_sym_266 (hG.aux_sym_582 2 g) (le_trans (by norm_num) (hG.aux_le_lem_4309 g))
    exact hG.aux_sym_32 (le_trans (by omega) a3) a3
  have h_step_43498 : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (aux_sym_5406.trans (aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl)))
  have h_step_40784 : G m ≤ G^[30] m := hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := h_step_40784
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := h_step_43498
      _ ≤ G'' g := aux_le_lem_10398 hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.aux_sym_582 30 m).trans (hm.trans h_step_43498)).trans (hG'.aux_sym_3857 le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.aux_sym_582 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.aux_sym_266 hm' hd
    calc G (m + d) ≤ G' (m + d) := aux_le_lem_10398 (c := 1) aux_sym_5952 (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := aux_le_lem_10398 hJ' (by norm_num) le_rfl

theorem aux_le_lem_5483 {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_5944 : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [aux_sym_5944]
  nlinarith

end AuxNs3019.AuxNs3294.AuxNs4794
