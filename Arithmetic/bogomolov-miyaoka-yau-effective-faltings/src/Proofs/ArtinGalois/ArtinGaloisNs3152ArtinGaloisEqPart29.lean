import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_4832 : IsArtinGaloisEqPred1268 := by
  intro hC h_mem_hyp_2910 h_step_hyp_12012 hRK hDA hNO h_eq_zero_hyp_4 h_step_hyp_9298
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN h_step_hyp_10362
  have hK : V.ArtinGaloisNs206 b := hRK L Ω F b S V hb hV
  obtain ⟨sp, h_step_hyp_46676, polynomial_rings_eq_lem_148, prop_fld_860⟩ := h_step_hyp_9298 L Ω F b S V hb hV f hN
  obtain ⟨h_card_hyp_132, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have h_step_hyp_43692 : ∀ β : S.CoreArithmeticNs3758, (fun x => sp x = S.matrix_linear_eq_lem_3368 β ∨ sp x = S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)) =
      fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β := fun β => by
    funext x
    rw [S.prop_fld_1118]
    exact propext or_comm
  have coreArithmeticDef_2740 : ∀ β ∈ S.convexMeasureDef_14, S.matrix_linear_eq_lem_3368 β ≠ β := by
    intro β hβ
    unfold MatrixLinearNs2202.convexMeasureDef_14 at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have h_mem_hyp_3108 : ∀ β ∈ S.convexMeasureDef_14, S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := by
    intro β hβ
    unfold MatrixLinearNs2202.convexMeasureDef_14
    rw [Set.Finite.mem_toFinset]
    show S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ≠ S.matrix_linear_eq_lem_3368 β
    rw [S.prop_fld_1118]
    exact fun h => coreArithmeticDef_2740 β hβ h.symm
  have coreArithmeticDef_1500 : ∀ β ∈ S.convexMeasureDef_14, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β), β.2.nat_deg_exists_lem (V.red β.1 x) = 1 ∧
      (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (V.red (S.matrix_linear_eq_lem_3368 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := h_step_hyp_10362 β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) = V.ConvexMeasureGenNs b f β := funext fun x => propext (polynomial_rings_eq_lem_148 β hβ x)
    have hg2 : V.Germ b (S.matrix_linear_eq_lem_3368 β) (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) := by
      rw [← h_step_hyp_43692 β]
      exact h_step_hyp_46676 (S.matrix_linear_eq_lem_3368 β)
    exact h_eq_zero_hyp_4 L Ω F b S V hb hV β hβ _ t (h_step_hyp_46676 β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.CoreArithmeticNs3758, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β),
      β.2.nat_deg_exists_lem (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.matrix_linear_exists_lem_1188 hC.val_fld_3306
    obtain ⟨a, ha, hr, -⟩ := (h_step_hyp_46676 β).lift β.2.polynomial_rings_exists_lem_18 (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! MatrixLinearNs612 hX1 IsCombinatoricsGraphExistsPred h_le_hyp_11368 hX2 h_mem_hyp_2592 hc using coreArithmeticDef_1500
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.CoreArithmeticNs3758 → F, ∀ β, par β = if β ∈ S.convexMeasureDef_14 then
      (if o β.1 < o (S.matrix_linear_eq_lem_3368 β).1 then MatrixLinearNs612 β else IsCombinatoricsGraphExistsPred (S.matrix_linear_eq_lem_3368 β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { toCoreArithmeticNs1792 := hV
      group := fun i a => (hK.prop_fld_744 i).2 a
      deriv_sum_eq_of_coeff_lem := ?_
      core_arithmetic_le_of_exp_norm_lem := fun β => (h_step_hyp_46676 β).core_arithmetic_le_of_exp_norm_lem
      value := fun β a ha => (h_step_hyp_46676 β).value a ha
      lift := fun β y hy => (h_step_hyp_46676 β).lift y hy
      slope := ?_
      par := ?_
      centre := prop_fld_860
      count := h_card_hyp_132
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.prop_fld_1822 i
    have hnc := ((h_mem_hyp_2910 L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact h_step_hyp_12012 L Ω F b hb (V.v i) (V.z i) a hz (hC.artinGaloisDef_748 Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((h_step_hyp_46676 β).slope a ha) ?_
    dsimp only
    rw [hK.matrix_linear_eq_of_ideal_lem_72 β a c h1]
    split_ifs with hβ
    · rw [hK.matrix_linear_eq_of_ideal_lem_72 (S.matrix_linear_eq_lem_3368 β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · have hβ' := h_mem_hyp_3108 β hβ
      have coeff_ne_zero_of_val_lem : β.1 ≠ (S.matrix_linear_eq_lem_3368 β).1 := (S.other β (coreArithmeticDef_2740 β hβ)).symm
      have hne' : o β.1 ≠ o (S.matrix_linear_eq_lem_3368 β).1 := fun h => coeff_ne_zero_of_val_lem (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = MatrixLinearNs612 β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.matrix_linear_eq_lem_3368 β) = IsCombinatoricsGraphExistsPred β := by
          rw [hpd, if_pos hβ', S.prop_fld_1118,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = IsCombinatoricsGraphExistsPred (S.matrix_linear_eq_lem_3368 β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.matrix_linear_eq_lem_3368 β) = MatrixLinearNs612 (S.matrix_linear_eq_lem_3368 β) := by
          rw [hpd, if_pos hβ', S.prop_fld_1118, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.matrix_linear_eq_lem_3368     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := h_le_hyp_11368 (S.matrix_linear_eq_lem_3368 β) hβ'
          rw [h_step_hyp_43692 β, core_arithmetic_eq_lem_23090] at h
          exact h
        · rw [e1]
          have h := h_mem_hyp_2592 (S.matrix_linear_eq_lem_3368 β) hβ'
          rw [S.prop_fld_1118] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
