import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_9618 : auxDef_12967 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.aux_sym_6199.aux_sym_5632
  have aux_sym_9042 := T.loc.fld_2024 L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, aux_sym_8753⟩ := (T.aux_sym_6199.form.fld_2117 L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := aux_sym_8753 (by
    rw [AuxStruct121.aux_sym_4658, zpow_one]
    exact ((aux_sym_9042.1 _ _ (aux_sym_9042.2 S M.toAuxStruct285 hM.toAuxStruct159 _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.fld_2277 L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨aux_sym_6713, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).aux_ne_zero_lem_598 hC.fld_124 hC.aux_sym_4124 hC.fld_949 β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 aux_sym_6713) u0, ?_⟩
    rw [hC.aux_sym_7194 _ _ _ _ _ (mul_ne_zero d0 aux_sym_6713) u0, hC.aux_sym_7194 _ _ _ _ _ d0 aux_sym_6713, u1, g1, hC.fld_1197 _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, aux_sym_10146, -⟩ := T.aux_sym_6199.fld_1918 L _ (S.X β.1) β.2 _ (β.2.aux_eq_lem_12895 hC.fld_1474)
    have := (aux_sym_10146 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.aux_lem_27824 (by omega) (β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_1014 hC.aux_sym_7194 this (.inr g1.ge)) (.inr u1.ge))

end aux_sym_5167.AuxNs6225.Loc
