import Proofs.Valuation.ValuationAlgHomSubringEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_15655 : auxDef_8299 := by
  intro hC h_step_37741 h_step_10585 hRK hDA hNO h_step_208 h_step_8171
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN h_step_9111
  have hK : V.AuxStruct41 b := hRK L Ω F b S V hb hV
  obtain ⟨sp, h_step_41252, aux_sym_446, aux_sym_4296⟩ := h_step_8171 L Ω F b S V hb hV f hN
  obtain ⟨h_step_40890, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have h_step_38594 : ∀ β : S.aux_sym_10325, (fun x => sp x = S.aux_sym_2786 β ∨ sp x = S.aux_sym_2786 (S.aux_sym_2786 β)) =
      fun x => sp x = β ∨ sp x = S.aux_sym_2786 β := fun β => by
    funext x
    rw [S.aux_sym_5386]
    exact propext or_comm
  have aux_sym_10268 : ∀ β ∈ S.aux_decl_114, S.aux_sym_2786 β ≠ β := by
    intro β hβ
    unfold AuxNs5357.aux_decl_114 at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have h_step_40254 : ∀ β ∈ S.aux_decl_114, S.aux_sym_2786 β ∈ S.aux_decl_114 := by
    intro β hβ
    unfold AuxNs5357.aux_decl_114
    rw [Set.Finite.mem_toFinset]
    show S.aux_sym_2786 (S.aux_sym_2786 β) ≠ S.aux_sym_2786 β
    rw [S.aux_sym_5386]
    exact fun h => aux_sym_10268 β hβ h.symm
  have aux_sym_5649 : ∀ β ∈ S.aux_decl_114, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β), β.2.aux_sym_61 (V.red β.1 x) = 1 ∧
      (S.aux_sym_2786 β).2.aux_sym_61 (V.red (S.aux_sym_2786 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := h_step_9111 β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β) = V.aux_sym_995 b f β := funext fun x => propext (aux_sym_446 β hβ x)
    have hg2 : V.Germ b (S.aux_sym_2786 β) (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β) := by
      rw [← h_step_38594 β]
      exact h_step_41252 (S.aux_sym_2786 β)
    exact h_step_208 L Ω F b S V hb hV β hβ _ t (h_step_41252 β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.aux_sym_10325, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β),
      β.2.aux_sym_61 (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.aux_eq_lem_12895 hC.fld_1474
    obtain ⟨a, ha, hr, -⟩ := (h_step_41252 β).lift β.2.aux_sym_350 (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! aux_sym_2118 hX1 aux_sym_489 h_step_40752 hX2 h_step_33477 hc using aux_sym_5649
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.aux_sym_10325 → F, ∀ β, par β = if β ∈ S.aux_decl_114 then
      (if o β.1 < o (S.aux_sym_2786 β).1 then aux_sym_2118 β else aux_sym_489 (S.aux_sym_2786 β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { toAuxStruct159 := hV
      group := fun i a => (hK.fld_1013 i).2 a
      aux_sym_1508 := ?_
      aux_sym_6565 := fun β => (h_step_41252 β).aux_sym_6565
      value := fun β a ha => (h_step_41252 β).value a ha
      lift := fun β y hy => (h_step_41252 β).lift y hy
      slope := ?_
      par := ?_
      centre := aux_sym_4296
      count := h_step_40890
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.fld_2311 i
    have hnc := ((h_step_37741 L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact h_step_10585 L Ω F b hb (V.v i) (V.z i) a hz (hC.aux_sym_5160 Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((h_step_41252 β).slope a ha) ?_
    dsimp only
    rw [hK.aux_sym_7887 β a c h1]
    split_ifs with hβ
    · rw [hK.aux_sym_7887 (S.aux_sym_2786 β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.aux_decl_114
    · have hβ' := h_step_40254 β hβ
      have aux_sym_8036 : β.1 ≠ (S.aux_sym_2786 β).1 := (S.other β (aux_sym_10268 β hβ)).symm
      have hne' : o β.1 ≠ o (S.aux_sym_2786 β).1 := fun h => aux_sym_8036 (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = aux_sym_2118 β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.aux_sym_2786 β) = aux_sym_489 β := by
          rw [hpd, if_pos hβ', S.aux_sym_5386,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = aux_sym_489 (S.aux_sym_2786 β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.aux_sym_2786 β) = aux_sym_2118 (S.aux_sym_2786 β) := by
          rw [hpd, if_pos hβ', S.aux_sym_5386, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.aux_sym_2786     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := h_step_40752 (S.aux_sym_2786 β) hβ'
          rw [h_step_38594 β, aux_eq_lem_14890] at h
          exact h
        · rw [e1]
          have h := h_step_33477 (S.aux_sym_2786 β) hβ'
          rw [S.aux_sym_5386] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end aux_sym_5167.AuxNs6291.AuxNs6813
