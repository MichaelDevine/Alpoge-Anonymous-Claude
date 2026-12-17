import Proofs.NumberField.NumberFieldPlaceMvpoly109

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs1001
open AuxNs2565 NumberField Height MvPolynomial Module V V.AuxNs417 Finset

private theorem eq_of_number_field_place_lem_4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem aux_lem_9900 : auxDef_10230 := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨aux_sym_3452, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact NumberFieldPlaceNs21.sum_le_of_place_finset_lem_3 w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have h_step_8070 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.aux_sym_311 lead, I t.1 ∉ Λ → w (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) = 1 := by
    intro t ht
    simp only [System.aux_sym_8902, h_step_8070, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact eq_of_number_field_place_lem_4 w (lt_of_le_of_ne (hr t.1) h1)
  have aux_sym_7472 : ∀ t : S.aux_sym_311 lead, I t.1 ∈ Λ →
      S.aux_sym_8902 lead x (aux_sym_3452, I, c) t = x (I t.1) / x (aux_sym_3452 (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.aux_sym_8902, h_step_8070, if_pos ht]
    simp
  have hu : ∀ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [aux_sym_7472 t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.aux_sym_311 lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨h_step_35628, hbound⟩ := hfr c hc0 hu
  refine ⟨(aux_sym_3452, I, c), ⟨h_step_35628, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases h_step_10388 : I t.1 ∈ Λ
    · refine ⟨I t.1, h_step_10388, aux_sym_3452 (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [aux_sym_7472 t h_step_10388] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t h_step_10388) ht
  · have hU : (∏ t : S.aux_sym_311 lead, if I t.1 ∈ Λ then 1 else w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (matrixDef_211 Λ x v I' J') = w.1 (matrixDef_211 Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end aux_sym_5167.AuxNs409.AuxNs1001
