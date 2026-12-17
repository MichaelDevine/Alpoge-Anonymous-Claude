import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786

namespace AuxNs6874

theorem aux_le_lem_9915 (q t : ℕ) :
    AuxNs306.auxDef_10092 q ≤ auxDef_8679 q t ∧ auxDef_4097 q t ≤ auxDef_8679 q t ∧ 20 ≤ auxDef_8679 q t := by
  have hs : AuxNs306.auxDef_10092 q = 7 * q + 40 := by
    simp only [AuxNs306.auxDef_10092, AuxNs306.auxDef_8804, AuxNs306.auxDef_716, AuxNs306.auxDef_7654]; ring
  have hl : auxDef_8679 q t = 6 * (t + 1) * (q + 1) * (AuxNs306.auxDef_10092 q + 1) := rfl
  rw [hl, auxDef_4097, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end AuxNs6874

theorem aux_lem_25022 : AuxNs6874 := by
  intro d q t _ hm hκ
  obtain ⟨aux_sym_8119, h_step_32379, h_step_42120⟩ := AuxNs6874.aux_le_lem_9915 q t
  have e : auxDef_2130 d q t = aux_decl_644 d q (auxDef_4097 q t) (AuxNs306.auxDef_10092 q) (auxDef_8679 q t) (auxDef_10095 q t)
      (aux_sym_4039 q t) := rfl
  have aux_sym_5223 : auxDef_6124 d q t = d + q + auxDef_8679 q t := rfl
  rw [e]
  generalize auxDef_6124 d q t = y at hm hκ aux_sym_5223 ⊢
  generalize aux_sym_4039 q t = κ at hκ ⊢
  generalize auxDef_10095 q t = m at hm ⊢
  generalize auxDef_8679 q t = l at aux_sym_8119 h_step_32379 h_step_42120 aux_sym_5223 ⊢
  generalize auxDef_4097 q t = r at h_step_32379 ⊢
  generalize AuxNs306.auxDef_10092 q = s at aux_sym_8119 ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @aux_lem_2205 0 y hy
  have n := @aux_lem_2205 1 y hy
  have Y : AuxNs1162 0 y 0 y := aux_lem_13695 Nat.lt_two_pow_self.le
  have L : AuxNs1162 0 y 0 l := Y.aux_sym_224 (by omega)
  have D : AuxNs1162 0 y 0 d := Y.aux_sym_224 (by omega)
  have Q : AuxNs1162 0 y 0 q := Y.aux_sym_224 (by omega)
  have S : AuxNs1162 0 y 0 s := Y.aux_sym_224 (by omega)
  have R : AuxNs1162 0 y 0 r := Y.aux_sym_224 (by omega)
  have M : AuxNs1162 0 y 6 m := aux_lem_13695 (by omega)
  have aux_sym_1090 := M.add (n₀ 1)
  have T := (n₀ 8).mul (aux_sym_1090.pow 2)
  have K' := ((n₀ 4).mul Q).mul aux_sym_1090
  have C := aux_sym_1090.mul (((n₀ 2).mul T).mul (L.add S))
  have G : AuxNs1162 0 y 14 (auxDef_11499 s l m) :=
    ((T.mul L).aux_sym_224 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : AuxNs1162 0 y 16 (auxDef_10147 q s l m) := (K'.mul G).mono (by decide)
  have E : AuxNs1162 1 y 42 (auxDef_10147 q s l m + κ + 1) := by
    have E' : AuxNs1162 1 y 42 (auxDef_10147 q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : AuxNs1162 1 y 44 (auxDef_4798 d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).aux_lem_612 (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : AuxNs1162 0 y 22 (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
