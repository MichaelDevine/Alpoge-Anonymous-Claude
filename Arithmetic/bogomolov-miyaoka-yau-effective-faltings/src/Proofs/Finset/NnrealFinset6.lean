import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_sym_8441 : auxDef_12706 := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.aux_sym_6199.aux_sym_5632
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have aux_sym_3452 := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have aux_sym_5923 := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.aux_sym_1380
  have en : ∀ {β}, β ∈ S.aux_sym_1207 ↔ β ∈ S.aux_decl_114 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.aux_sym_1207, S.val (S.aux_sym_2786 β).1 = 2 ∧ S.aux_sym_3399 β ∈ S.aux_sym_1207 := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have h_step_20022 := fun γ => M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 γ hE.small.2.le
  have aux_sym_7413 := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.aux_sym_8482.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.aux_sym_8482.1 h)).2 ((hE.aux_sym_8482.2 β (hE.aux_sym_8482.1 h)).mp h)
  have aux_sym_7758 := fun β h => aux_sym_7413 β h s hP.mem.1 (hP.node β (en.1 (hE.aux_sym_8482.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => aux_sym_7413 β h t hP.mem.2.1 (hP.node β (en.1 (hE.aux_sym_8482.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.aux_decl_114, ∀ a, AuxNs6072 X M (S.aux_sym_2786 γ) k s t a → AuxNs6072 X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, aux_sym_6589, rfl⟩
    rw [M.aux_lem_29337] at hu aux_sym_6589
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 aux_sym_6589, ?_⟩
    rw [(T.loc.fld_450 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, auxDef_5431 M β a → AuxNs6072 X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.aux_sym_8482.1 hβ)).1
    obtain ⟨a1, m1, g1, aux_sym_1112, -, e1⟩ := (aux_sym_7758 β hβ).2
    obtain ⟨a0, aux_sym_9946, aux_sym_6713, aux_sym_3185, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, aux_sym_7933⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := id β
    rw [aux_decl_441, e1, aux_sym_5959 n1 _ m1 _ (aux_sym_7635 μ hE.small.2.le _ aux_sym_1112)] at l1
    rw [aux_decl_441, e0, aux_sym_5959 n1 _ aux_sym_9946 _ (aux_sym_7635 μ hE.small.2.le _ aux_sym_3185)] at aux_sym_7933
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, aux_sym_9762.aux_sym_210] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have aux_sym_6612 : M.red β.1 a1 ≠ 0 := fun h => by simp [h, aux_sym_9762.aux_sym_210] at l1
      rw [hC.aux_sym_7194 _ _ _ _ _ x0 aux_sym_6612, x1] at l1
      exact (aux_sym_9762.aux_iff_lem_31 _ hC aux_sym_6612 (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (aux_sym_9762.aux_iff_lem_8 _ hC (hm.value β _ aux_sym_9946).1).mpr <| by
      by_cases aux_sym_6612 : M.red β.1 a0 = 0
      · exact .inl aux_sym_6612
      · rw [aux_sym_9762.aux_iff_lem_967 _ (mul_ne_zero x0 aux_sym_6612), hC.aux_sym_7194 _ _ _ _ _ x0 aux_sym_6612, x1] at aux_sym_7933
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace aux_sym_9946 : a0 ∈ M.ring hC β := aux_sym_9946
    replace aux_sym_1112 : g1 ∈ M.ring hC β := aux_sym_1112
    replace aux_sym_3185 : aux_sym_6713 ∈ M.ring hC β := aux_sym_3185
    have aux_sym_1323 := mul_mem m1 aux_sym_3185
    have aux_sym_1492 := mul_mem aux_sym_9946 (neg_mem aux_sym_1112)
    obtain ⟨d0, d1⟩ := ((aux_sym_5923 β).2.2.2 _ (add_mem aux_sym_1323 aux_sym_1492)).2.2.2.mp (by
      rw [(aux_sym_4725 _ aux_sym_1323 _ aux_sym_1492).1, (aux_sym_4725 _ m1 _ aux_sym_3185).2, (aux_sym_4725 _ aux_sym_9946 _ (neg_mem aux_sym_1112)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem aux_sym_3185 (mul_mem (h_step_20022 β) ha)) (mul_mem aux_sym_9946 ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem aux_sym_1112 (mul_mem (h_step_20022 β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have aux_sym_1028 : ∀ γ : S.aux_sym_10325, S.d γ.1 = 0 → S.aux_sym_2786 γ ∉ E → ∀ a ∈ M.AuxStruct4 γ, AuxNs6072 X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨h_step_52365, aux_sym_2499⟩ := Finset.mem_filter.mp hδ
    have aux_sym_9003 : S.aux_sym_2786 δ ∈ S.aux_sym_1207 := en.2 ⟨S.aux_sym_1375.mpr h_step_52365, (hS.2 δ h_step_52365).mp (aux_sym_2499 ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.aux_sym_2786 β).1 := by
      by_cases h2 : S.aux_sym_2786 δ ∈ E
      · exact ⟨_, h2, by rw [S.aux_sym_5386, aux_sym_2499]⟩
      · obtain ⟨f1, -, -, aux_sym_9157⟩ := fb _ aux_sym_9003
        exact ⟨_, not_not.mp (mt (hE.aux_sym_8482.2 _ aux_sym_9003).mpr h2), by
          rw [(aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl), S.aux_sym_5386, aux_sym_2499]⟩
    obtain ⟨u, hu, e'⟩ := (aux_sym_7758 β hβ).1 γ e fun h2 => h' (by rwa [h2, S.aux_sym_5386])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha aux_sym_5952
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (aux_sym_5952 (.inl h1))
  by_cases h2 : S.aux_sym_2786 γ ∈ E
  · exact fl γ (S.aux_sym_1375.mp (en.1 (hE.aux_sym_8482.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (aux_sym_5952 (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact aux_sym_1028 γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.aux_decl_114
  · exact fl γ h4 _ (aux_sym_1028 _ ((hS.2 _ (S.aux_sym_1375.mpr h4)).mpr (by rwa [S.aux_sym_5386])) (by rwa [S.aux_sym_5386]) a
      (by rwa [M.aux_lem_29337]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((aux_sym_5923 γ).2.2.2 _ ((aux_sym_3452 s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((aux_sym_5923 γ).2.2.2 _ ((aux_sym_3452 t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end aux_sym_5167.AuxNs6225.Loc
