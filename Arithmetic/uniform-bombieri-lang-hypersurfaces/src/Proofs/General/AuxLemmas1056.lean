import Proofs.NumberField.NumberFieldMvpolyFinrank96
import Proofs.General.AuxLemmas1068

namespace aux_sym_5167.AuxNs1180

open V.aux_sym_7037 AuxNs228 AuxNs3108

theorem aux_sym_6674 (mono : AuxNs4873.mvpolyDef_181) {m : ℕ} (hm : 16 ≤ m) (levels : AuxNs896 fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → aevalDef_24 G → P G') :
    (numberFieldFinrankLogDef_111 fun g => ack (m + 3) (g + 5)) ∧ (aevalDef_24 fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := AuxNs4873.aux_lem_25289 hm
  have k' := AuxNs4873.aux_lem_25289 (hm.trans m.le_succ)
  have hK' : aux_sym_8606 (ack (m + 1))^[5] := aux_lem_22480 (by omega)
  have up : ∀ b, aux_sym_1727 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := aux_le_lem_2857 (by omega) fun _ => le_rfl
  have top : ∀ b, aux_sym_1727 (aux_sym_1727 (aux_sym_1727 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (aux_le_lem_2857 (by omega) (aux_le_lem_2857 (by omega) (aux_le_lem_2857 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (AuxNs4873.aux_le_lem_4464 _ b)
  have two := AuxNs4873.aux_le_lem_5110 (m := m) (by omega)
  have le := AuxNs4873.aux_lem_14281 mono hm
  have mid := hK'.aux_sym_1554 (i := 2) (by norm_num)
  generalize aux_sym_1727 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have aux_sym_4494 := hG.aux_lem_28837 1 fun _ h => aux_lem_20194 levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.aux_sym_351 (hG.aux_sym_582 5 n) (hG.aux_sym_1341 (hG.aux_sym_1341 (hG.aux_sym_266 (hG.aux_sym_582 2 n)
      (le_trans (by norm_num) (hG.aux_le_lem_4309 n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.aux_sym_1727
  have aux_sym_6979 := hH.aux_lem_28837 0 fun _ h => aux_lem_10872 k'.good k'.good.aux_sym_5424 h k'.aux_sym_8186 k'.aux_sym_7831
    (aux_sym_4494 _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨aux_sym_4494.next hG (by norm_num) _ two, aux_sym_6979.next hH (by norm_num) _ top,
    (hH.aux_lem_28837 1 fun _ h => step _ _ h (aux_sym_6979.at hH 1)).next hH (by norm_num) _ top⟩

end aux_sym_5167.AuxNs1180
