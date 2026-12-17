module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_5167.V.aux_sym_7037

variable {G G' : ℕ → ℕ}

theorem aux_le_lem_5064 (hG : aux_sym_8606 G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have aux_sym_5406 : t ^ n ≤ G^[1] g := hG.aux_sym_32 (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.aux_le_lem_2123 g
    rw [Function.iterate_one]
    omega
  have h_step_40366 : n + M ≤ G^[2] g :=
    hG.aux_sym_266 (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.aux_sym_351 htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.aux_sym_266 h_step_40366 h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.aux_sym_266 (hG.up aux_sym_5406 (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.aux_sym_266 hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem aux_le_lem_4716 (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have h_step_35702 : G (G (G^[8] g)) ≤ G^[10] g := hG.aux_le_lem_6 hA
  have aux_sym_5406 : t ^ n ≤ G^[1] g := hG.aux_sym_32 (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans aux_sym_5406) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.aux_le_lem_55 hA
  refine ⟨hL.le (hG.aux_sym_266 hc' hfac) (by norm_num), hL.le h_step_35702 (by norm_num), hL.le hA (by norm_num),
    (hG.aux_sym_117 _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.aux_sym_117 _)⟩

end aux_sym_5167.AuxNs890.AuxNs1452
