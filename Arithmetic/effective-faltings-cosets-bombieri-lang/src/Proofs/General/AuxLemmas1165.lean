import Proofs.General.AuxLemmas1132
import Proofs.General.AuxLeLemmas110

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786 aux_sym_5167.AuxStruct14

namespace AuxNs5187

theorem aux_lem_12982 {h y y' c a : ℕ} (ha : AuxNs1162 h y c a) (hy : y ≤ y') : AuxNs1162 h y' c a :=
  ha.trans (aux_lem_28060 (h + 2) (Nat.add_le_add_right hy c))

theorem aux_le_lem_293 (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ auxDef_3824 s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem aux_le_lem_8926 (s q t : ℕ) : auxDef_4097 q t ≤ auxDef_3824 s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem aux_le_lem_7185 (d q l : ℕ) : AuxNs306.auxDef_9730 q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + AuxNs306.auxDef_716 q + 1) / 2) := by positivity
  have h : 4 ^ ((l + AuxNs306.auxDef_716 q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold AuxNs306.auxDef_716; omega)
  unfold AuxNs306.auxDef_9730
  omega

theorem aux_lem_15048 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    AuxNs1162 0 y 20 (auxDef_10147 q s l m) := by
  have n := @aux_lem_2205 0 y hy
  have Y : AuxNs1162 0 y 0 y := aux_lem_13695 Nat.lt_two_pow_self.le
  have M : AuxNs1162 0 y 5 (m + 1) := aux_lem_13695 hm
  show AuxNs1162 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.aux_sym_224 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.aux_sym_224 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

theorem aux_lem_29304 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    AuxNs1162 0 y 20 (auxDef_4765 d q r) := by
  have n := @aux_lem_2205 0 y hy
  have Y : AuxNs1162 0 y 0 y := aux_lem_13695 Nat.lt_two_pow_self.le
  have D := Y.aux_sym_224 hd
  have Q := Y.aux_sym_224 hq
  have R := Y.aux_sym_224 hr
  show AuxNs1162 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

end AuxNs5187

open AuxNs5187 in
theorem aux_lem_32646 : AuxNs5187 := by
  intro d q t hq _ ha K
  have hl : 24 ≤ auxDef_8679 q t := aux_le_lem_293 _ q t hq
  have hr : auxDef_4097 q t ≤ auxDef_8679 q t := aux_le_lem_8926 _ q t
  have hy : 20 ≤ auxDef_6124 d q t := by unfold auxDef_6124; omega
  have hd : d ≤ auxDef_6124 d q t := by unfold auxDef_6124; omega
  have hq' : q ≤ auxDef_6124 d q t := by unfold auxDef_6124; omega
  have hl' : auxDef_8679 q t ≤ auxDef_6124 d q t := by unfold auxDef_6124; omega
  have hy' : 20 ≤ 4 * auxDef_6124 d q t + 130 := by omega
  have hb : auxDef_6124 d q t ≤ 4 * auxDef_6124 d q t + 130 := by omega
  have ha' : auxDef_3782 d q t ^ 4 ≤ 2 ^ (4 * auxDef_6124 d q t + 130) :=
    ha.trans (Nat.pow_le_pow_right two_pos (by omega))
  have O := aux_lem_12982 (aux_lem_13562 (le_add_right hy) K.aux_sym_4025).aux_sym_4025 (by omega :
    auxDef_6124 d q t + (100 + 30) ≤ 4 * auxDef_6124 d q t + 130)
  have J := aux_lem_3605 hy' ha' O
  have n := @aux_lem_2205 1 _ hy'
  have Q := (J.add (n 1)).mul O
  have A := aux_lem_12982 (aux_lem_15048 (s := AuxNs306.auxDef_10092 q) hy hq' hl'
    (aux_le_lem_7185 d q (auxDef_8679 q t))).up hb
  have C := aux_lem_12982 (aux_lem_29304 hy hd hq' (hr.trans hl')).up hb
  have D : AuxNs1162 1 (4 * auxDef_6124 d q t + 130) 0 d :=
    (aux_lem_13695 Nat.lt_two_pow_self.le).aux_sym_224 (hd.trans hb)
  have X := ((n 3).mul A).add ((n 8).mul D)
  exact ((((((X.add ((n 2).mul Q)).add (n 1)).mul C).add J).add Q).add (n 1)).mono (by decide)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
