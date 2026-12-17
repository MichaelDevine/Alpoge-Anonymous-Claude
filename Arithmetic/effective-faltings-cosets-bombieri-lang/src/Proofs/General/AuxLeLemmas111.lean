import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786

private theorem aux_le_lem_8410 (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ auxDef_8679 q t := by
  unfold auxDef_8679 auxDef_3824
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (AuxNs306.auxDef_10092 q + 1) := by gcongr <;> omega

theorem aux_lem_1991 : auxDef_3860 := by
  intro d q t hq hm
  have hl : auxDef_8679 q t ≤ auxDef_6124 d q t := by unfold auxDef_6124; omega
  have hq' : q ≤ auxDef_6124 d q t := by unfold auxDef_6124; omega
  have hy : 20 ≤ auxDef_6124 d q t := (aux_le_lem_8410 q t hq).trans hl
  have n := @aux_lem_2205 0 (auxDef_6124 d q t) hy
  have L : AuxNs1162 0 (auxDef_6124 d q t) 0 (auxDef_8679 q t) := aux_lem_13695 (hl.trans Nat.lt_two_pow_self.le)
  have Q : AuxNs1162 0 (auxDef_6124 d q t) 0 q := aux_lem_13695 (hq'.trans Nat.lt_two_pow_self.le)
  have A : AuxNs1162 0 (auxDef_6124 d q t) 4 (AuxNs306.auxDef_8804 q + 2) :=
    (((n 7).mul Q).add (n 39)).aux_sym_224 (by unfold AuxNs306.auxDef_8804 AuxNs306.auxDef_716 AuxNs306.auxDef_7654; omega)
  have M : AuxNs1162 0 (auxDef_6124 d q t) 6 (auxDef_10095 q t) := aux_lem_13695 (by omega)
  have S : AuxNs1162 0 (auxDef_6124 d q t) 6 (2 ^ (2 * auxDef_10095 q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.aux_lem_612 S).aux_sym_224
    (aux_le_lem_8394 (2 * auxDef_10095 q t) (2 * (8 * (auxDef_10095 q t + 1) ^ 2 * (auxDef_8679 q t + (AuxNs306.auxDef_8804 q + 2)))))).mono
    (by decide)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
